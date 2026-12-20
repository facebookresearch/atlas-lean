/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

namespace MetaMathlibExt
namespace LeidenShells
/-- **The two primes.** The flag selects the prime: `p false` is $29$ and `p true` is $61$. -/
@[expose] public def p (b : Bool) : ℕ := if b then 61 else 29
/-- **Both selected numbers are prime.** `p b` is prime for either value of the flag. -/
public instance primeP (b : Bool) : Fact (p b).Prime := ⟨by cases b <;> decide⟩
/-- **The residue field.** `K b` is the integers modulo `p b`. -/
public abbrev K (b : Bool) := ZMod (p b)
/-- **Integer vectors with four coordinates.** `V` is $\mathbb Z^4$, as functions on `Fin 4`. -/
public abbrev V := Fin 4 → ℤ
/-- **Squared Euclidean norm.** For $x\in\mathbb Z^4$, `normSq x` is
$x_0^2+x_1^2+x_2^2+x_3^2$. -/
@[expose] public def normSq (x : V) := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2
/-- **Admissible parameters.** A pair $u,v$ of residues modulo `p b` is admissible when
$u^2+v^2=-1$. -/
public abbrev admissible {b : Bool} (u v : K b) := u^2 + v^2 = -1
/-- **The defining congruences as an additive map.** For residues $u,v$ modulo `p b`, send
$x\in\mathbb Z^4$ to the pair of residues $(x_2-ux_0-vx_1,\ x_3-ux_1+vx_0)$. -/
public def mapL {b : Bool} (u v : K b) : V →+ K b × K b where
  toFun x := ((x 2 : K b)-u*(x 0 : K b)-v*(x 1 : K b),
    (x 3 : K b)-u*(x 1 : K b)+v*(x 0 : K b))
  map_zero' := by simp
  map_add' := by intro x y; ext <;> simp <;> ring
/-- **The congruence lattice $L_{u,v}$.** The kernel of `mapL u v`: the vectors $x$ with
$x_2-ux_0-vx_1$ and $x_3-ux_1+vx_0$ both zero modulo `p b`. -/
public abbrev lattice {b : Bool} (u v : K b) := (mapL u v).ker
/-- **The shell of squared norm $p$.** The integer vectors $x$ with `normSq x` equal to
`p b`. -/
public abbrev shell (b : Bool) := {x : V // normSq x=(p b:ℤ)}
private lemma eqL {b : Bool} (u v : K b) (x : V) : x∈lattice u v ↔
    (x 2 : K b)=u*(x 0 : K b)+v*(x 1 : K b) ∧ (x 3 : K b)=u*(x 1 : K b)-v*(x 0 : K b) := by
  change (_,_)=(0,0) ↔ _; rw [Prod.mk.injEq]; constructor
  · rintro ⟨h,k⟩; exact ⟨by linear_combination h,by linear_combination k⟩
  · rintro ⟨h,k⟩; exact ⟨by linear_combination h,by linear_combination k⟩
private lemma idx {b : Bool} (u v : K b) : (lattice u v).index=(p b)^2 := by
  have sur : Function.Surjective (mapL u v) := by
    rintro ⟨x,y⟩; obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨c,rfl⟩ := ZMod.intCast_surjective y
    refine ⟨![0,0,a,c],?_⟩; simp [mapL]
  rw [AddSubgroup.index_eq_card,Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective
    (mapL u v) sur).toEquiv,
    Nat.card_prod,Nat.card_zmod]; ring
private lemma divisible {b : Bool} {u v : K b} (h : admissible u v) (x : V) (hx : x ∈ lattice u v) :
    (p b:ℤ)∣normSq x := by
  obtain ⟨hc,hd⟩ := (eqL u v x).mp hx; apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  simp only [normSq,Int.cast_add,Int.cast_pow,hc,hd]; linear_combination ((x 0:K b)^2+(x 1:K b)^2)*h
private lemma minimum {b : Bool} {u v : K b} (h : admissible u v) (x : V) (hx : x ∈ lattice u
    v) (ne : x ≠ 0) :
    (p b:ℤ)≤normSq x := by
  have pos : 0<normSq x := by
    by_contra! le; apply ne; funext i; fin_cases i <;> dsimp <;> unfold normSq at le <;>
                                  nlinarith [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2),
                                    sq_nonneg (x 3)]
  exact Int.le_of_dvd pos (divisible h x hx)
/-- **Shell sizes used for indexing.** `total false` is $240$ and `total true` is $496$. -/
@[expose] public def total (b : Bool) := if b then 496 else 240
/-- **Index type of the shell table.** `I b` is `Fin (total b)`. -/
public abbrev I (b : Bool) := Fin (total b)
private instance nzI (b : Bool) : NeZero (total b) := ⟨by cases b <;> decide⟩
private def key (a c d e : ℤ) := (a+7).toNat+15*(c+7).toNat+225*(d+7).toNat+3375*(e+7).toNat
private def unpack (k : ℕ) : V := ![((k%15:ℕ):ℤ)-7,((k/15%15:ℕ):ℤ)-7,
  ((k/225%15:ℕ):ℤ)-7,((k/3375%15:ℕ):ℤ)-7]
private def ks0Part0 : Array ℕ := #[25277,24857,18557,32057,25757,25337,24813,18513,32013,
    25713,24603,15153,35403,25953,
    17883,31383,14733,34983,15633,35883,19233,32733,24663,15213]
private def ks0Part1 : Array ℕ := #[35463,26013,24903,18603,32103,25803,24799,18499,31999,
    25699,24379,11779,38779,26179,
    17659,31159,11359,38359,12259,39259,19459,32959,24439,11839]
private def ks0Part2 : Array ℕ := #[38839,26239,24919,18619,32119,25819,25235,24575,15125,
    35375,25925,24365,11765,38765,
    26165,24185,14285,34535,11135,38135,8435,42185,12485,39485]
private def ks0Part3 : Array ℕ := #[16085,36335,26435,24455,11855,38855,26255,24695,15245,
    35495,26045,25385,24787,18487,
    31987,25687,17827,31327,14677,34927,15577,35827,19177,32677]
private def ks0Part4 : Array ℕ := #[17617,31117,11317,38317,12217,39217,19417,32917,24157,
    14257,34507,11107,38107,8407,
    42157,12457,39457,16057,36307,26407,17437,30937,7987,41737]
private def ks0Part5 : Array ℕ := #[8887,42637,19687,33187,24217,14317,34567,11167,38167,8467,
    42217,12517,39517,16117,
    36367,26467,17707,31207,11407,38407,12307,39307,19507,33007]
private def ks0Part6 : Array ℕ := #[17947,31447,14797,35047,15697,35947,19297,32797,24937,
    18637,32137,25837,25239,24579,
    15129,35379,25929,24369,11769,38769,26169,24189,14289,34539]
private def ks0Part7 : Array ℕ := #[11139,38139,8439,42189,12489,39489,16089,36339,26439,
    24459,11859,38859,26259,24699,
    15249,35499,26049,25389,24805,18505,32005,25705,24385,11785]
private def ks0Part8 : Array ℕ := #[38785,26185,17665,31165,11365,38365,12265,39265,19465,
    32965,24445,11845,38845,26245,
    24925,18625,32125,25825,24821,18521,32021,25721,24611,15161]
private def ks0Part9 : Array ℕ := #[35411,25961,17891,31391,14741,34991,15641,35891,19241,
    32741,24671,15221,35471,26021,
    24911,18611,32111,25811,25287,24867,18567,32067,25767,25347]
private def ks0 (n : ℕ) : ℕ := ((#[ks0Part0,ks0Part1,ks0Part2,ks0Part3,ks0Part4,ks0Part5,
    ks0Part6,ks0Part7,ks0Part8,
    ks0Part9] : Array (Array ℕ))[n/24]!).getD (n%24) 0
private def lookup0_0 : List (ℕ×ℕ) := [(19177,94)]
private def lookup0_1 : List (ℕ×ℕ) := [(14733,16),(32005,188),(24385,190)]
private def lookup0_2 : List (ℕ×ℕ) := [(34927,91),(31117,97),(19687,122)]
private def lookup0_3 : List (ℕ×ℕ) := [(26165,62)]
private def lookup0_4 : List (ℕ×ℕ) := [(25277,0)]
private def lookup0_5 : List (ℕ×ℕ) := [(38359,41),(15245,80)]
private def lookup0_6 : List (ℕ×ℕ) := [(17659,38),(35947,149),(32137,154)]
private def lookup0_7 : List (ℕ×ℕ) := [(38107,108),(26169,164)]
private def lookup0_8 : List (ℕ×ℕ) := []
private def lookup0_9 : List (ℕ×ℕ) := [(32013,8),(15249,182),(14741,220)]
private def lookup0_10 : List (ℕ×ℕ) := [(26045,82)]
private def lookup0_11 : List (ℕ×ℕ) := [(24903,26),(12457,111),(38365,197)]
private def lookup0_12 : List (ℕ×ℕ) := [(15633,18),(15125,56),(17665,194)]
private def lookup0_13 : List (ℕ×ℕ) := [(36335,73),(35827,93)]
private def lookup0_14 : List (ℕ×ℕ) := [(31383,15),(11317,98),(26049,184),(25287,234)]
private def lookup0_15 : List (ℕ×ℕ) := [(18557,2)]
private def lookup0_16 : List (ℕ×ℕ) := [(39259,43),(15129,158)]
private def lookup0_17 : List (ℕ×ℕ) := [(26179,37),(25925,58),(36339,175),(32021,212)]
private def lookup0_18 : List (ℕ×ℕ) := []
private def lookup0_19 : List (ℕ×ℕ) := [(26435,74),(24911,230)]
private def lookup0_20 : List (ℕ×ℕ) := [(39517,132),(15641,222)]
private def lookup0_21 : List (ℕ×ℕ) := [(42185,69),(25929,160)]
private def lookup0_22 : List (ℕ×ℕ) := [(25803,29),(24787,84),(39265,199),(31391,219)]
private def lookup0_23 : List (ℕ×ℕ) := [(34567,126),(26439,176),(26185,193)]
private def lookup0_24 : List (ℕ×ℕ) := [(32917,103)]
private def lookup0_25 : List (ℕ×ℕ) := [(24663,22),(12217,100),(8407,109),(42189,171),(18567,236)]
private def lookup0_26 : List (ℕ×ℕ) := []
private def lookup0_27 : List (ℕ×ℕ) := [(24919,50),(24157,104)]
private def lookup0_28 : List (ℕ×ℕ) := [(19459,44),(11839,47)]
private def lookup0_29 : List (ℕ×ℕ) := []
private def lookup0_30 : List (ℕ×ℕ) := [(35463,24),(38765,61),(25811,233)]
private def lookup0_31 : List (ℕ×ℕ) := [(32797,151)]
private def lookup0_32 : List (ℕ×ℕ) := []
private def lookup0_33 : List (ℕ×ℕ) := [(25687,87),(14257,105),(24925,206),(24671,226)]
private def lookup0_34 : List (ℕ×ℕ) := [(24799,30),(38769,163),(19465,200),(11845,203)]
private def lookup0_35 : List (ℕ×ℕ) := [(38135,67)]
private def lookup0_36 : List (ℕ×ℕ) := []
private def lookup0_37 : List (ℕ×ℕ) := []
private def lookup0_38 : List (ℕ×ℕ) := [(25819,53),(32677,95),(17437,116),(35471,228)]
private def lookup0_39 : List (ℕ×ℕ) := [(12485,70),(38139,169)]
private def lookup0_40 : List (ℕ×ℕ) := [(15153,11),(33187,123),(17947,144),(24805,186)]
private def lookup0_41 : List (ℕ×ℕ) := []
private def lookup0_42 : List (ℕ×ℕ) := []
private def lookup0_43 : List (ℕ×ℕ) := [(12489,172)]
private def lookup0_44 : List (ℕ×ℕ) := [(38779,36),(31159,39),(11855,76),(25825,209)]
private def lookup0_45 : List (ℕ×ℕ) := [(25953,13),(25699,33),(36367,134),(24937,152)]
private def lookup0_46 : List (ℕ×ℕ) := []
private def lookup0_47 : List (ℕ×ℕ) := [(17827,88)]
private def lookup0_48 : List (ℕ×ℕ) := [(24813,6),(11859,178),(15161,215)]
private def lookup0_49 : List (ℕ×ℕ) := []
private def lookup0_50 : List (ℕ×ℕ) := [(38785,192),(31165,195)]
private def lookup0_51 : List (ℕ×ℕ) := [(26467,135),(25705,189)]
private def lookup0_52 : List (ℕ×ℕ) := []
private def lookup0_53 : List (ℕ×ℕ) := [(32057,3),(8435,68),(42217,130),(38407,139),(25961,217)]
private def lookup0_54 : List (ℕ×ℕ) := [(17707,136)]
private def lookup0_55 : List (ℕ×ℕ) := [(24439,46),(24185,63),(16057,113)]
private def lookup0_56 : List (ℕ×ℕ) := [(19233,20),(11359,40),(25837,155),(24821,210)]
private def lookup0_57 : List (ℕ×ℕ) := [(24695,79),(8439,170)]
private def lookup0_58 : List (ℕ×ℕ) := [(34983,17),(11107,107)]
private def lookup0_59 : List (ℕ×ℕ) := [(25713,9),(24189,165)]
private def lookup0_60 : List (ℕ×ℕ) := []
private def lookup0_61 : List (ℕ×ℕ) := [(18603,27),(14285,64),(24699,181),(24445,202)]
private def lookup0_62 : List (ℕ×ℕ) := [(35495,81),(11365,196)]
private def lookup0_63 : List (ℕ×ℕ) := [(32067,237)]
private def lookup0_64 : List (ℕ×ℕ) := [(25337,5),(24575,55),(39307,141),(19241,224)]
private def lookup0_65 : List (ℕ×ℕ) := [(14797,146),(14289,166)]
private def lookup0_66 : List (ℕ×ℕ) := [(32959,45),(35499,183),(34991,221)]
private def lookup0_67 : List (ℕ×ℕ) := [(12259,42),(38167,128),(25721,213)]
private def lookup0_68 : List (ℕ×ℕ) := [(24579,157)]
private def lookup0_69 : List (ℕ×ℕ) := [(35883,19),(35375,57),(18611,231)]
private def lookup0_70 : List (ℕ×ℕ) := []
private def lookup0_71 : List (ℕ×ℕ) := [(24455,75),(12517,131)]
private def lookup0_72 : List (ℕ×ℕ) := [(18487,85),(14677,90),(32965,201)]
private def lookup0_73 : List (ℕ×ℕ) := [(35379,159),(12265,198)]
private def lookup0_74 : List (ℕ×ℕ) := [(25347,239)]
private def lookup0_75 : List (ℕ×ℕ) := [(24459,177)]
private def lookup0_76 : List (ℕ×ℕ) := [(30937,117),(19507,142),(15697,148)]
private def lookup0_77 : List (ℕ×ℕ) := [(26239,49),(18619,51),(35891,223)]
private def lookup0_78 : List (ℕ×ℕ) := [(31447,145)]
private def lookup0_79 : List (ℕ×ℕ) := []
private def lookup0_80 : List (ℕ×ℕ) := []
private def lookup0_81 : List (ℕ×ℕ) := [(11765,60),(41737,119)]
private def lookup0_82 : List (ℕ×ℕ) := []
private def lookup0_83 : List (ℕ×ℕ) := [(16085,72),(15577,92),(26245,205),(18625,207)]
private def lookup0_84 : List (ℕ×ℕ) := [(18499,31)]
private def lookup0_85 : List (ℕ×ℕ) := [(31327,89),(8467,129),(11769,162)]
private def lookup0_86 : List (ℕ×ℕ) := [(11135,66)]
private def lookup0_87 : List (ℕ×ℕ) := [(39457,112),(24217,124),(16089,174)]
private def lookup0_88 : List (ℕ×ℕ) := []
private def lookup0_89 : List (ℕ×ℕ) := [(25235,54)]
private def lookup0_90 : List (ℕ×ℕ) := [(38317,99),(34507,106),(11139,168),(18505,187)]
private def lookup0_91 : List (ℕ×ℕ) := [(17617,96)]
private def lookup0_92 : List (ℕ×ℕ) := [(24857,1),(24603,10),(42637,121),(31207,137)]
private def lookup0_93 : List (ℕ×ℕ) := [(26255,78),(14317,125),(25239,156)]
private def lookup0_94 : List (ℕ×ℕ) := [(32733,21)]
private def lookup0_95 : List (ℕ×ℕ) := [(11779,35),(18637,153)]
private def lookup0_96 : List (ℕ×ℕ) := []
private def lookup0_97 : List (ℕ×ℕ) := [(35403,12),(26259,180)]
private def lookup0_98 : List (ℕ×ℕ) := [(18513,7)]
private def lookup0_99 : List (ℕ×ℕ) := [(32103,28)]
private def lookup0_100 : List (ℕ×ℕ) := [(15213,23),(24611,214)]
private def lookup0_101 : List (ℕ×ℕ) := [(39217,101),(11785,191)]
private def lookup0_102 : List (ℕ×ℕ) := [(32741,225),(24867,235)]
private def lookup0_103 : List (ℕ×ℕ) := [(25757,4),(17883,14)]
private def lookup0_104 : List (ℕ×ℕ) := [(38839,48),(11407,138)]
private def lookup0_105 : List (ℕ×ℕ) := [(26013,25),(35411,216)]
private def lookup0_106 : List (ℕ×ℕ) := [(18521,211)]
private def lookup0_107 : List (ℕ×ℕ) := [(32111,232)]
private def lookup0_108 : List (ℕ×ℕ) := [(24365,59),(15221,227)]
private def lookup0_109 : List (ℕ×ℕ) := []
private def lookup0_110 : List (ℕ×ℕ) := [(31987,86),(38845,204)]
private def lookup0_111 : List (ℕ×ℕ) := [(17891,218)]
private def lookup0_112 : List (ℕ×ℕ) := [(25385,83),(36307,114),(24369,161)]
private def lookup0_113 : List (ℕ×ℕ) := [(19417,102),(7987,118),(26021,229),(25767,238)]
private def lookup0_114 : List (ℕ×ℕ) := [(33007,143)]
private def lookup0_115 : List (ℕ×ℕ) := [(32119,52),(39485,71),(16117,133),(12307,140)]
private def lookup0_116 : List (ℕ×ℕ) := [(25389,185)]
private def lookup0_117 : List (ℕ×ℕ) := []
private def lookup0_118 : List (ℕ×ℕ) := [(34535,65),(26407,115),(11167,127)]
private def lookup0_119 : List (ℕ×ℕ) := [(39489,173)]
private def lookup0_120 : List (ℕ×ℕ) := [(38855,77),(42157,110),(19297,150)]
private def lookup0_121 : List (ℕ×ℕ) := [(32125,208)]
private def lookup0_122 : List (ℕ×ℕ) := [(31999,32),(24379,34),(35047,147),(34539,167)]
private def lookup0_123 : List (ℕ×ℕ) := []
private def lookup0_124 : List (ℕ×ℕ) := [(8887,120),(38859,179)]
private def lookup0_125 : List (ℕ×ℕ) := []
private def lookup0_126 : List (ℕ×ℕ) := []
private def look0 (k : ℕ) := (((#[lookup0_0,lookup0_1,lookup0_2,lookup0_3,lookup0_4,lookup0_5,
    lookup0_6,lookup0_7,
    lookup0_8,lookup0_9,lookup0_10,lookup0_11,lookup0_12,lookup0_13,lookup0_14,lookup0_15,
    lookup0_16,lookup0_17,lookup0_18,lookup0_19,lookup0_20,lookup0_21,lookup0_22,
    lookup0_23,lookup0_24,lookup0_25,lookup0_26,lookup0_27,lookup0_28,lookup0_29,
    lookup0_30,lookup0_31,lookup0_32,lookup0_33,lookup0_34,lookup0_35,lookup0_36,
    lookup0_37,lookup0_38,lookup0_39,lookup0_40,lookup0_41,lookup0_42,lookup0_43,
    lookup0_44,lookup0_45,lookup0_46,lookup0_47,lookup0_48,lookup0_49,lookup0_50,
    lookup0_51,lookup0_52,lookup0_53,lookup0_54,lookup0_55,lookup0_56,lookup0_57,
    lookup0_58,lookup0_59,lookup0_60,lookup0_61,lookup0_62,lookup0_63,lookup0_64,
    lookup0_65,lookup0_66,lookup0_67,lookup0_68,lookup0_69,lookup0_70,lookup0_71,
    lookup0_72,lookup0_73,lookup0_74,lookup0_75,lookup0_76,lookup0_77,lookup0_78,
    lookup0_79,lookup0_80,lookup0_81,lookup0_82,lookup0_83,lookup0_84,lookup0_85,
    lookup0_86,lookup0_87,lookup0_88,lookup0_89,lookup0_90,lookup0_91,lookup0_92,
    lookup0_93,lookup0_94,lookup0_95,lookup0_96,lookup0_97,lookup0_98,lookup0_99,
    lookup0_100,lookup0_101,lookup0_102,lookup0_103,lookup0_104,lookup0_105,lookup0_106,
    lookup0_107,lookup0_108,lookup0_109,lookup0_110,lookup0_111,lookup0_112,lookup0_113,
    lookup0_114,lookup0_115,lookup0_116,lookup0_117,lookup0_118,lookup0_119,lookup0_120,
    lookup0_121,lookup0_122,lookup0_123,lookup0_124,lookup0_125,lookup0_126]:Array (List
      (ℕ×ℕ)))[k%127]!).lookup k).getD 0
private def ks1Part0 : Array ℕ := #[18075,31575,18975,32475,18135,31635,19035,32535,25231,
    24571,15121,35371,25921,24361,
    11761,38761,26161,24181,14281,34531,11131,38131,8431,42181]
private def ks1Part1 : Array ℕ := #[12481,39481,16081,36331,26431,24451,11851,38851,26251,
    24691,15241,35491,26041,25381,
    25217,17597,31097,11297,38297,12197,39197,19397,32897,10877]
private def ks1Part2 : Array ℕ := #[37877,12677,39677,23957,5057,45557,26657,10937,37937,
    12737,39737,17717,31217,11417,
    38417,12317,39317,19517,33017,25397,24543,15093,35343,25893]
private def ks1Part3 : Array ℕ := #[17583,31083,11283,38283,12183,39183,19383,32883,17373,
    30873,7923,41673,8823,42573,
    19623,33123,23913,5013,45513,26613,10653,37653,7503,41253]
private def ks1Part4 : Array ℕ := #[9303,43053,12903,39903,13833,34083,4383,44883,5733,46233,
    16533,36783,10713,37713,7563,
    41313,9363,43113,12963,39963,24003,5103,45603,26703]
private def ks1Part5 : Array ℕ := #[17493,30993,8043,41793,8943,42693,19743,33243,17733,31233,
    11433,38433,12333,39333,
    19533,33033,24723,15273,35523,26073,24319,11719,38719,26119]
private def ks1Part6 : Array ℕ := #[23899,4999,45499,26599,10459,37459,4159,44659,5959,46459,
    13159,40159,24019,5119,45619,
    26719,24499,11899,38899,26299,18005,31505,18905,32405]
private def ks1Part7 : Array ℕ := #[10835,37835,12635,39635,10625,37625,7475,41225,9275,43025,
    12875,39875,16955,30455,
    1205,48455,2105,49355,20105,33605,17015,30515,1265,48515]
private def ks1Part8 : Array ℕ := #[2165,49415,20165,33665,10745,37745,7595,41345,9395,43145,
    12995,39995,10985,37985,
    12785,39785,18215,31715,19115,32615,24097,14197,34447,11047]
private def ks1Part9 : Array ℕ := #[38047,8347,42097,12397,39397,15997,36247,26347,23887,4987,
    45487,26587,13777,34027,
    4327,44827,5677,46177,16477,36727,10417,37417,4117,44617]
private def ks1Part10 : Array ℕ := #[5917,46417,13117,40117,7087,40837,3937,44437,6187,46687,
    9787,43537,10507,37507,4207,
    44707,6007,46507,13207,40207,13897,34147,4447,44947]
private def ks1Part11 : Array ℕ := #[5797,46297,16597,36847,24037,5137,45637,26737,24277,
    14377,34627,11227,38227,8527,
    42277,12577,39577,16177,36427,26527,18009,31509,18909,32409]
private def ks1Part12 : Array ℕ := #[10839,37839,12639,39639,10629,37629,7479,41229,9279,
    43029,12879,39879,16959,30459,
    1209,48459,2109,49359,20109,33609,17019,30519,1269,48519]
private def ks1Part13 : Array ℕ := #[2169,49419,20169,33669,10749,37749,7599,41349,9399,43149,
    12999,39999,10989,37989,
    12789,39789,18219,31719,19119,32619,24325,11725,38725,26125]
private def ks1Part14 : Array ℕ := #[23905,5005,45505,26605,10465,37465,4165,44665,5965,46465,
    13165,40165,24025,5125,45625,
    26725,24505,11905,38905,26305,24551,15101,35351,25901]
private def ks1Part15 : Array ℕ := #[17591,31091,11291,38291,12191,39191,19391,32891,17381,
    30881,7931,41681,8831,42581,
    19631,33131,23921,5021,45521,26621,10661,37661,7511,41261]
private def ks1Part16 : Array ℕ := #[9311,43061,12911,39911,13841,34091,4391,44891,5741,46241,
    16541,36791,10721,37721,7571,
    41321,9371,43121,12971,39971,24011,5111,45611,26711]
private def ks1Part17 : Array ℕ := #[17501,31001,8051,41801,8951,42701,19751,33251,17741,
    31241,11441,38441,12341,39341,
    19541,33041,24731,15281,35531,26081,25227,17607,31107,11307]
private def ks1Part18 : Array ℕ := #[38307,12207,39207,19407,32907,10887,37887,12687,39687,
    23967,5067,45567,26667,10947,
    37947,12747,39747,17727,31227,11427,38427,12327,39327,19527]
private def ks1Part19 : Array ℕ := #[33027,25407,25243,24583,15133,35383,25933,24373,11773,
    38773,26173,24193,14293,34543,
    11143,38143,8443,42193,12493,39493,16093,36343,26443,24463]
private def ks1Part20 : Array ℕ := #[11863,38863,26263,24703,15253,35503,26053,25393,18089,
    31589,18989,32489,18149,31649,
    19049,32549]
private def ks1 (n : ℕ) : ℕ := ((#[ks1Part0,ks1Part1,ks1Part2,ks1Part3,ks1Part4,ks1Part5,
    ks1Part6,ks1Part7,ks1Part8,
    ks1Part9,ks1Part10,ks1Part11,ks1Part12,ks1Part13,ks1Part14,ks1Part15,ks1Part16,
    ks1Part17,ks1Part18,ks1Part19,ks1Part20] : Array (Array ℕ))[n/24]!).getD (n%24) 0
private def lookup1_0 : List (ℕ×ℕ) := [(43053,97),(24003,116),(3937,246),(38227,276),(37465,341)]
private def lookup1_1 : List (ℕ×ℕ) := [(15241,34),(48515,191),(39879,299),(17019,308),(9399,
    320),(38863,481)]
private def lookup1_2 : List (ℕ×ℕ) := [(4447,262),(37721,397)]
private def lookup1_3 : List (ℕ×ℕ) := [(11433,130),(10417,236),(44707,255)]
private def lookup1_4 : List (ℕ×ℕ) := [(32897,46),(9275,176),(12577,279),(11307,431)]
private def lookup1_5 : List (ℕ×ℕ) := [(12197,43),(46233,105),(30993,121),(48519,311)]
private def lookup1_6 : List (ℕ×ℕ) := [(26041,36),(2165,192)]
private def lookup1_7 : List (ℕ×ℕ) := [(33027,456),(25407,457)]
private def lookup1_8 : List (ℕ×ℕ) := [(15121,10),(9787,250),(9279,296),(43061,385),(24011,
    404),(12327,453)]
private def lookup1_9 : List (ℕ×ℕ) := [(36331,27),(12963,114),(31505,165),(4327,230)]
private def lookup1_10 : List (ℕ×ℕ) := [(7503,94),(45603,118),(41793,123),(26299,163),(33665,
    195),(2169,312)]
private def lookup1_11 : List (ℕ×ℕ) := [(39635,171),(23887,224),(11441,418),(26173,466)]
private def lookup1_12 : List (ℕ×ℕ) := [(31635,5),(30873,81),(49415,193),(37985,205)]
private def lookup1_13 : List (ℕ×ℕ) := [(25921,12),(33033,135),(31509,285),(46241,393),(31001,
    409),(15253,484)]
private def lookup1_14 : List (ℕ×ℕ) := [(12333,132),(33669,315),(32907,436)]
private def lookup1_15 : List (ℕ×ℕ) := [(26431,28),(10937,55),(39639,291),(12207,433)]
private def lookup1_16 : List (ℕ×ℕ) := [(24019,156),(4207,254),(49419,313),(37989,325),(26305,355)]
private def lookup1_17 : List (ℕ×ℕ) := [(42181,23),(41673,83),(36847,267),(12971,402)]
private def lookup1_18 : List (ℕ×ℕ) := [(5733,104),(8527,277),(7511,382),(45611,406),(41801,
    411),(26053,486)]
private def lookup1_19 : List (ℕ×ℕ) := []
private def lookup1_20 : List (ℕ×ℕ) := [(32405,167),(24277,272),(30881,369),(15133,460)]
private def lookup1_21 : List (ℕ×ℕ) := [(42693,125),(45487,226),(33041,423),(36343,477)]
private def lookup1_22 : List (ℕ×ℕ) := [(24025,348),(12341,420)]
private def lookup1_23 : List (ℕ×ℕ) := [(32535,7),(16533,106),(5103,117),(23899,144)]
private def lookup1_24 : List (ℕ×ℕ) := [(36727,235),(32409,287)]
private def lookup1_25 : List (ℕ×ℕ) := [(39903,99),(46507,257),(41681,371),(10947,445),(25933,462)]
private def lookup1_26 : List (ℕ×ℕ) := [(38761,15),(45619,158),(37745,197),(14377,273),(5741,
    392),(31649,493)]
private def lookup1_27 : List (ℕ×ℕ) := [(40159,155),(39397,220),(26443,478)]
private def lookup1_28 : List (ℕ×ℕ) := [(42573,85)]
private def lookup1_29 : List (ℕ×ℕ) := [(23905,336),(42701,413),(42193,473)]
private def lookup1_30 : List (ℕ×ℕ) := [(34447,214),(37749,317)]
private def lookup1_31 : List (ℕ×ℕ) := [(38131,21),(37877,48),(16541,394),(5111,405)]
private def lookup1_32 : List (ℕ×ℕ) := [(24543,68),(9303,96),(45625,350)]
private def lookup1_33 : List (ℕ×ℕ) := [(26703,119),(15273,137),(45499,146),(37625,173),
    (40165,347),(39911,387)]
private def lookup1_34 : List (ℕ×ℕ) := [(39785,207),(4987,225),(24037,268)]
private def lookup1_35 : List (ℕ×ℕ) := [(12481,24),(11719,141),(30515,189)]
private def lookup1_36 : List (ℕ×ℕ) := [(13117,242),(42581,373)]
private def lookup1_37 : List (ℕ×ℕ) := [(12737,57),(35343,70),(23913,88),(38899,162),(37629,
    293),(32549,495)]
private def lookup1_38 : List (ℕ×ℕ) := [(41313,111),(26073,139),(6007,256),(39789,327),(38773,465)]
private def lookup1_39 : List (ℕ×ℕ) := [(5119,157),(20105,186),(30519,309),(45505,338)]
private def lookup1_40 : List (ℕ×ℕ) := [(11851,30),(10835,168),(44617,239),(24551,356),(9311,384)]
private def lookup1_41 : List (ℕ×ℕ) := [(18075,0),(12995,202),(11725,333),(26711,407),(15281,
    425),(37887,438)]
private def lookup1_42 : List (ℕ×ℕ) := [(8043,122),(37507,253)]
private def lookup1_43 : List (ℕ×ℕ) := [(20109,306),(38905,354),(38143,471)]
private def lookup1_44 : List (ℕ×ℕ) := [(26587,227),(45637,270),(10839,288)]
private def lookup1_45 : List (ℕ×ℕ) := [(10713,108),(10459,148),(12999,322),(5125,349),(35351,
    358),(23921,376)]
private def lookup1_46 : List (ℕ×ℕ) := [(4999,145),(41321,399),(26081,427)]
private def lookup1_47 : List (ℕ×ℕ) := [(45513,90),(34083,101),(12747,447),(12493,474)]
private def lookup1_48 : List (ℕ×ℕ) := [(12875,178),(16177,281)]
private def lookup1_49 : List (ℕ×ℕ) := [(8431,22),(7923,82),(26719,159)]
private def lookup1_50 : List (ℕ×ℕ) := [(8051,410)]
private def lookup1_51 : List (ℕ×ℕ) := [(24181,17),(11227,275),(10465,340)]
private def lookup1_52 : List (ℕ×ℕ) := [(18975,2),(44883,103),(36247,222),(12879,298),(5005,
    337),(11863,480)]
private def lookup1_53 : List (ℕ×ℕ) := [(24691,33),(39677,50),(8943,124),(4117,238),(10721,396)]
private def lookup1_54 : List (ℕ×ℕ) := [(18215,208),(13897,260)]
private def lookup1_55 : List (ℕ×ℕ) := [(26725,351),(45521,378),(34091,389),(18089,488)]
private def lookup1_56 : List (ℕ×ℕ) := [(38283,75),(26599,147)]
private def lookup1_57 : List (ℕ×ℕ) := [(14281,18),(17583,72),(5137,269),(7931,370)]
private def lookup1_58 : List (ℕ×ℕ) := [(35491,35),(19743,126),(26347,223),(18219,328)]
private def lookup1_59 : List (ℕ×ℕ) := []
private def lookup1_60 : List (ℕ×ℕ) := [(24571,9),(8823,84),(5013,89),(43113,113),(42097,218),
    (44891,391)]
private def lookup1_61 : List (ℕ×ℕ) := [(37653,93),(13777,228),(8951,412),(8443,472)]
private def lookup1_62 : List (ℕ×ℕ) := [(24319,140),(12635,170),(1205,182),(46417,241),(26605,339)]
private def lookup1_63 : List (ℕ×ℕ) := [(38417,62),(10985,204),(39687,440),(24193,467)]
private def lookup1_64 : List (ℕ×ℕ) := [(17717,59),(16955,180),(38291,363)]
private def lookup1_65 : List (ℕ×ℕ) := [(35371,11),(19623,86),(4383,102),(19115,210),(17591,
    360),(24703,483)]
private def lookup1_66 : List (ℕ×ℕ) := [(12639,290),(1209,302),(19751,414),(18989,490)]
private def lookup1_67 : List (ℕ×ℕ) := [(24451,29),(39183,77),(26737,271),(10989,324)]
private def lookup1_68 : List (ℕ×ℕ) := [(48455,183),(16959,300),(24325,332),(8831,372),(5021,
    377),(43121,401)]
private def lookup1_69 : List (ℕ×ℕ) := [(46297,265),(19119,330),(37661,381),(14293,468)]
private def lookup1_70 : List (ℕ×ℕ) := [(38297,42),(26613,91),(7563,110),(41345,199),(40837,
    245),(35503,485)]
private def lookup1_71 : List (ℕ×ℕ) := [(25217,38),(17597,39)]
private def lookup1_72 : List (ℕ×ℕ) := [(48459,303),(24583,459)]
private def lookup1_73 : List (ℕ×ℕ) := [(2105,184),(19631,374),(4391,390),(38427,452)]
private def lookup1_74 : List (ℕ×ℕ) := [(39317,64),(38047,216),(41349,319),(17727,449)]
private def lookup1_75 : List (ℕ×ℕ) := [(5917,240),(40207,259),(39191,365)]
private def lookup1_76 : List (ℕ×ℕ) := [(12903,98),(46177,233)]
private def lookup1_77 : List (ℕ×ℕ) := [(11761,14),(41225,175),(33605,187),(10745,196),(2109,
    304),(35383,461)]
private def lookup1_78 : List (ℕ×ℕ) := [(13159,154),(12397,219),(46687,249),(26621,379),(7571,398)]
private def lookup1_79 : List (ℕ×ℕ) := [(31575,1),(16081,26),(19383,78),(38433,131),(49355,
    185),(37417,237),(24463,479)]
private def lookup1_80 : List (ℕ×ℕ) := [(36783,107),(17733,128),(39577,280),(38307,432)]
private def lookup1_81 : List (ℕ×ℕ) := [(39197,44),(23957,51),(41229,295),(33609,307),(10749,
    316),(25227,428),(17607,429)]
private def lookup1_82 : List (ℕ×ℕ) := [(11131,20),(10877,47),(44659,151),(5797,264)]
private def lookup1_83 : List (ℕ×ℕ) := [(34627,274),(49359,305)]
private def lookup1_84 : List (ℕ×ℕ) := [(26119,143),(10625,172),(13165,346),(12911,386),(39327,454)]
private def lookup1_85 : List (ℕ×ℕ) := [(25231,8),(39963,115),(24723,136),(12785,206)]
private def lookup1_86 : List (ℕ×ℕ) := [(19517,65)]
private def lookup1_87 : List (ℕ×ℕ) := [(16597,266),(19391,366),(38441,419)]
private def lookup1_88 : List (ℕ×ℕ) := [(11899,161),(10629,292),(44665,343),(36791,395),(17741,416)]
private def lookup1_89 : List (ℕ×ℕ) := [(26251,32),(5677,232),(12789,326),(11773,464)]
private def lookup1_90 : List (ℕ×ℕ) := [(32475,3),(39333,133),(35523,138),(26125,335)]
private def lookup1_91 : List (ℕ×ℕ) := [(45557,53),(37937,56),(6187,248),(39207,434),(23967,
    441),(16093,476)]
private def lookup1_92 : List (ℕ×ℕ) := [(9363,112),(43145,201),(31715,209),(8347,217),(10887,437)]
private def lookup1_93 : List (ℕ×ℕ) := [(19397,45),(10507,252),(39971,403),(24731,424),(31589,489)]
private def lookup1_94 : List (ℕ×ℕ) := [(17493,120),(24097,212),(16477,234),(11905,353),(11143,470)]
private def lookup1_95 : List (ℕ×ℕ) := [(31083,73),(4159,150)]
private def lookup1_96 : List (ℕ×ℕ) := [(33243,127),(43149,321),(31719,329),(19527,455)]
private def lookup1_97 : List (ℕ×ℕ) := [(25243,458)]
private def lookup1_98 : List (ℕ×ℕ) := [(18005,164),(39341,421),(35531,426)]
private def lookup1_99 : List (ℕ×ℕ) := [(43025,177),(20165,194)]
private def lookup1_100 : List (ℕ×ℕ) := [(14197,213),(9371,400)]
private def lookup1_101 : List (ℕ×ℕ) := [(18135,4),(17373,80),(4165,342),(45567,443),(37947,
    446),(26263,482)]
private def lookup1_102 : List (ℕ×ℕ) := [(31217,60),(19533,134),(30455,181),(7595,198),(7087,
    244),(18009,284),(17501,408)]
private def lookup1_103 : List (ℕ×ℕ) := [(33123,87),(32615,211),(43537,251),(43029,297),
    (20169,314),(31091,361),(19407,435)]
private def lookup1_104 : List (ℕ×ℕ) := [(24361,13),(12677,49),(5057,52),(46459,153),(33251,
    415),(32489,491)]
private def lookup1_105 : List (ℕ×ℕ) := [(41253,95),(36427,282)]
private def lookup1_106 : List (ℕ×ℕ) := [(30459,301),(7599,318)]
private def lookup1_107 : List (ℕ×ℕ) := [(15093,69),(11283,74),(32619,331)]
private def lookup1_108 : List (ℕ×ℕ) := [(25381,37)]
private def lookup1_109 : List (ℕ×ℕ) := [(31097,40),(18905,166),(7475,174),(17381,368)]
private def lookup1_110 : List (ℕ×ℕ) := [(46465,345),(19541,422)]
private def lookup1_111 : List (ℕ×ℕ) := [(39481,25),(38719,142),(34147,261),(26527,283),(33131,375)]
private def lookup1_112 : List (ℕ×ℕ) := [(19035,6),(25893,71),(10653,92),(40117,243),(31227,450)]
private def lookup1_113 : List (ℕ×ℕ) := [(39737,58),(42277,278),(18909,286),(7479,294),(41261,383)]
private def lookup1_114 : List (ℕ×ℕ) := [(34531,19),(26657,54),(11417,61),(44437,247),(12687,
    439),(5067,442)]
private def lookup1_115 : List (ℕ×ℕ) := [(24499,160),(15101,357),(11291,362),(18149,492)]
private def lookup1_116 : List (ℕ×ℕ) := [(38851,31),(37835,169),(44947,263),(24373,463)]
private def lookup1_117 : List (ℕ×ℕ) := [(32883,79),(13833,100),(5959,152),(39995,203),(38725,334)]
private def lookup1_118 : List (ℕ×ℕ) := [(12183,76),(31233,129),(34027,229)]
private def lookup1_119 : List (ℕ×ℕ) := [(31107,430)]
private def lookup1_120 : List (ℕ×ℕ) := [(37839,289),(25901,359),(10661,380),(25393,487)]
private def lookup1_121 : List (ℕ×ℕ) := [(11297,41),(37713,109),(37459,149),(39999,323),(24505,352)]
private def lookup1_122 : List (ℕ×ℕ) := [(1265,190),(15997,221)]
private def lookup1_123 : List (ℕ×ℕ) := [(44827,231),(5965,344),(39747,448),(39493,475)]
private def lookup1_124 : List (ℕ×ℕ) := [(33017,66),(25397,67),(39875,179),(17015,188),(9395,
    200),(26667,444),(11427,451)]
private def lookup1_125 : List (ℕ×ℕ) := [(12317,63),(11047,215),(32891,367),(13841,388)]
private def lookup1_126 : List (ℕ×ℕ) := [(26161,16),(13207,258),(1269,310),(12191,364),(31241,
    417),(34543,469),(19049,494)]
private def look1 (k : ℕ) := (((#[lookup1_0,lookup1_1,lookup1_2,lookup1_3,lookup1_4,lookup1_5,
    lookup1_6,lookup1_7,
    lookup1_8,lookup1_9,lookup1_10,lookup1_11,lookup1_12,lookup1_13,lookup1_14,lookup1_15,
    lookup1_16,lookup1_17,lookup1_18,lookup1_19,lookup1_20,lookup1_21,lookup1_22,
    lookup1_23,lookup1_24,lookup1_25,lookup1_26,lookup1_27,lookup1_28,lookup1_29,
    lookup1_30,lookup1_31,lookup1_32,lookup1_33,lookup1_34,lookup1_35,lookup1_36,
    lookup1_37,lookup1_38,lookup1_39,lookup1_40,lookup1_41,lookup1_42,lookup1_43,
    lookup1_44,lookup1_45,lookup1_46,lookup1_47,lookup1_48,lookup1_49,lookup1_50,
    lookup1_51,lookup1_52,lookup1_53,lookup1_54,lookup1_55,lookup1_56,lookup1_57,
    lookup1_58,lookup1_59,lookup1_60,lookup1_61,lookup1_62,lookup1_63,lookup1_64,
    lookup1_65,lookup1_66,lookup1_67,lookup1_68,lookup1_69,lookup1_70,lookup1_71,
    lookup1_72,lookup1_73,lookup1_74,lookup1_75,lookup1_76,lookup1_77,lookup1_78,
    lookup1_79,lookup1_80,lookup1_81,lookup1_82,lookup1_83,lookup1_84,lookup1_85,
    lookup1_86,lookup1_87,lookup1_88,lookup1_89,lookup1_90,lookup1_91,lookup1_92,
    lookup1_93,lookup1_94,lookup1_95,lookup1_96,lookup1_97,lookup1_98,lookup1_99,
    lookup1_100,lookup1_101,lookup1_102,lookup1_103,lookup1_104,lookup1_105,lookup1_106,
    lookup1_107,lookup1_108,lookup1_109,lookup1_110,lookup1_111,lookup1_112,lookup1_113,
    lookup1_114,lookup1_115,lookup1_116,lookup1_117,lookup1_118,lookup1_119,lookup1_120,
    lookup1_121,lookup1_122,lookup1_123,lookup1_124,lookup1_125,lookup1_126]:Array (List
      (ℕ×ℕ)))[k%127]!).lookup k).getD 0
/-- **The shell table.** `vector b i` is the vector stored at index $i$ of a fixed table of
`total b` entries; each entry is decoded from base-15 digits, with coordinates in
$[-7,7]$. -/
public def vector (b : Bool) (i : I b) := unpack ((if b then ks1 else ks0) i.val)
private def locate (b : Bool) (x : V) : I b := Fin.ofNat _ ((if b then look1 else look0) (key
    (x 0) (x 1) (x 2) (x 3)))
private lemma coordBound (b : Bool) (x : V) (h : normSq x = p b) (i : Fin 4) : -7≤x i ∧ x i≤7 := by
  have le : (p b:ℤ)≤61 := by cases b <;> decide
  have v : x i^2≤61 := by fin_cases i <;> dsimp <;> unfold normSq at h <;>
                              nlinarith [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2),
                                sq_nonneg (x 3)]
  constructor <;> by_contra! hi <;> nlinarith
private def digit (x : Fin 15) : ℤ := (x.val:ℤ)-7
set_option maxHeartbeats 1700000 in
-- Each integral vector on either shell lies in the cube of side fifteen.
private lemma enumerated (b : Bool) (x : V) (hx : normSq x = p b) : vector b (locate b x) = x := by
  let a (i:Fin 4) : Fin 15 := ⟨(x i+7).toNat,by have := coordBound b x hx i; omega⟩
  have rep : x= ![digit (a 0),digit (a 1),digit (a 2),digit (a 3)] := by
    funext i
    fin_cases i <;> dsimp [a,digit] <;> have := coordBound b x hx 0 <;> have :=
      coordBound b x hx 1 <;> have := coordBound b x hx 2 <;> have := coordBound b x hx 3 <;> omega
  have check := (by decide +kernel : ∀ (b:Bool) (i j k l:Fin 15),
    let x:V:= ![digit i,digit j,digit k,digit l]
    normSq x=p b → ∀ t:Fin 4,vector b (locate b x) t=x t) b (a 0) (a 1) (a 2) (a 3)
  rw [←rep] at check; exact funext (check hx)
private lemma onShell (b : Bool) (i : I b) : normSq (vector b i)=p b :=
  (by decide +kernel : ∀ (b:Bool) (i:I b),normSq (vector b i)=p b) b i
private def enum (b : Bool) : I b ≃ shell b where
  toFun i := ⟨vector b i,onShell b i⟩
  invFun x := locate b x.val
  left_inv := (by decide +kernel : ∀ (b:Bool) (i:I b),locate b (vector b i)=i) b
  right_inv x := Subtype.ext (enumerated b x.val x.2)
private def graph (b : Bool) (u v : K b) (i : I b) := let x:=vector b i
  decide ((x 2:K b)=u*(x 0:K b)+v*(x 1:K b) ∧ (x 3:K b)=u*(x 1:K b)-v*(x 0:K b))
private def part (b : Bool) (u v : K b) := Finset.univ.filter (fun i:I b => graph b u v i=true)
private lemma sizePart (b : Bool) (u v : K b) (h : admissible u v) : (part b u v).card=8 := by
  exact (by decide +kernel : ∀ (b:Bool) (u v:K b),admissible u v → (part b u v).card=8) b u v h
/-- **The admissible parameter pairs.** The finite set of pairs $(u,v)$ of residues modulo
`p b` with $u^2+v^2=-1$. -/
public def params (b : Bool) := Finset.univ.filter (fun t:K b×K b => admissible t.1 t.2)
private def holds (b : Bool) (i : I b) := (params b).filter (fun z => graph b z.1 z.2 i=true)
/-- **Vectors supported on one coordinate pair.** A vector $x$ is exceptional when
$x_0=x_1=0$ or $x_2=x_3=0$. -/
public abbrev exceptional (x : V) := (x 0=0 ∧ x 1=0) ∨ (x 2=0 ∧ x 3=0)
private lemma cover (b : Bool) (i : I b) : (holds b i).card=if exceptional (vector b i) then 0
    else 1 := by
  exact (by decide +kernel : ∀ (b:Bool) (i:I b),(holds b i).card=if exceptional
    (vector b i) then 0 else 1) b i
private lemma sized (b : Bool) (u v : K b) (h : admissible u v) : Nat.card {x:shell b //
    x.val∈lattice u v}=8 := by
  let e := (enum b).subtypeEquiv (p:=fun i => i∈part b u v) (q:=fun x => x.val∈lattice u v) (by
    intro i; rw [part,Finset.mem_filter]
    simp only [Finset.mem_univ,true_and,graph,decide_eq_true_eq]; exact (eqL ..).symm)
  rw [←Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe,sizePart _ _ _ h]
private lemma each (b : Bool) (x : shell b) : ((params b).filter (fun z => x.val∈lattice z.1
    z.2)).card=if exceptional x.val then 0 else 1 := by
  obtain ⟨i,rfl⟩:=(enum b).surjective x
  have eq : (params b).filter (fun z => vector b i∈lattice z.1 z.2)=holds b i := by
    ext z; simp only [holds,Finset.mem_filter,graph,decide_eq_true_eq,eqL]
  change ((params b).filter (fun z => vector b i∈lattice z.1 z.2)).card=_
  rw [eq]; exact cover b i
end LeidenShells
open LeidenShells

/-- **Shortest shells of the four-square lattices at twenty-nine and sixty-one.**
Let $p=29$ or $61$. For $u^2+v^2=-1$ over $\mathbb F_p$, consider the lattice
$c\equiv ua+vb$, $d\equiv ub-va\pmod p$ in $\mathbb Z^4$. It has index $p^2$ and exactly
eight shortest vectors, of squared norm $p$. There are 28 such lattices at 29 and 60 at
61. Their shortest vectors are disjoint. Of the 240 and 496 representations of $p$ by
four squares, respectively, precisely 16 are omitted at each prime: those supported on
the first or last coordinate pair, from $(5,2)$ or $(6,5)$ by signs and interchange.

Source: The underlying problem is posed as an exercise in Peter Stevenhagen, *Number Rings*,
online version of 23 September 2026,
[§5, exercise 12, p. 63](https://websites.math.leidenuniv.nl/algebra/ant.pdf#page=63). -/
public theorem shortest_shells_of_the_four_square_lattices_at_twenty_nine_and_sixty_one :
    (∀ b:Bool,(params b).card=p b-1 ∧ Nat.card (shell b)=total b) ∧
    (∀ (b:Bool) (u v:K b),admissible u v → (lattice u v).index=(p b)^2 ∧
      (∀ x:V,x∈lattice u v → x≠0 → (p b:ℤ)≤normSq x) ∧ Nat.card {x:shell b // x.val∈lattice u
        v}=8) ∧
    (∀ (b:Bool) (x:shell b),((params b).filter (fun z => x.val∈lattice z.1 z.2)).card=if
      exceptional x.val then 0 else 1) ∧
    (∀ b:Bool,Nat.card {x:shell b // exceptional x.val}=16) := by
  refine ⟨?_,fun b u v h => ⟨idx u v,minimum h,sized b u v h⟩,each,?_⟩
  · intro b
    exact ⟨(by decide +kernel : ∀ b:Bool,(params b).card=p b-1) b,(Nat.card_congr
      (enum b).symm).trans (Nat.card_fin _)⟩
  · intro b; let e := {i:I b // exceptional (vector b i)}
    have eq : Nat.card {x:shell b // exceptional x.val}=Nat.card e := (Nat.card_congr
      ((enum b).subtypeEquiv (p:=fun i => exceptional (vector b i)) (q:=fun x => exceptional
        x.val) (fun _ => Iff.rfl))).symm
    rw [eq]; change Nat.card e=16; classical
    let A:=Finset.univ.filter (fun i:I b => exceptional (vector b i))
    have f:e ≃ A := Equiv.subtypeEquivRight (fun i => by
        simp [A]); rw [Nat.card_congr f,Nat.card_eq_fintype_card,Fintype.card_coe]
    exact (by decide +kernel : ∀ b:Bool,(Finset.univ.filter (fun i:I b => exceptional
      (vector b i))).card=16) b
end MetaMathlibExt
