/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! # Tagging a retained distinct batch and testing one independent fresh draw -/

@[expose] public section
namespace TagRepeat
open Finset

/-- **The mass of a distinct batch is the product of its label masses before normalization.**
On a finite pool sum the products over all subsets of the prescribed size.
For independent draws, conditioning on distinct labels forgets a common
factorial from the possible orders. Empty products are one and an impossible
size gives zero. The register is defined for rational input weights.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies independent draws.
The distinct-batch normalizer is local. Defined here. -/
def stock {I : Type*} (p : I → ℚ) (U : Finset I) (k : ℕ) :=
  ∑ S ∈ U.powersetCard k, ∏ i ∈ S,p i

private theorem split {I : Type*} [DecidableEq I] (p : I → ℚ) (U : Finset I) (i : I)
    (off : i ∉ U) (k : ℕ) : stock p (insert i U) (k+1)=stock p U (k+1)+p i*stock p U k := by
  dsimp only [stock]; rw [powersetCard_succ_insert off]
  have no S (hm : S ∈ U.powersetCard k) : i ∉ S := fun h => off ((mem_powersetCard.mp hm).1 h)
  rw [sum_union (by
    apply disjoint_left.mpr; intro S sm img; obtain ⟨T,tm,rfl⟩:=mem_image.mp img
    exact off ((mem_powersetCard.mp sm).1 (mem_insert_self ..)))]
  rw [sum_image (by intro a am b bm eq; have t:=congrArg (fun S : Finset I => S.erase i) eq
                    simpa [erase_insert (no a am),erase_insert (no b bm)] using t),mul_sum]
  congr 1; exact sum_congr rfl (fun S sm => prod_insert (no S sm))

/-- **The named tag is a uniform choice from the retained distinct batch.**
From a finite alphabet independently draw k plus one labels, retaining only
batches without a repetition; choose one of their positions uniformly. For
a named label its tag probability is its weight times the mass of k-subsets
of the other names divided by the batch size and the full normalizer. For
positive masses a batch no larger than the alphabet has positive normalizer.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The joint text supplies independent
samples. The tag measurement is local. Defined here. -/
def tag {I : Type*} [Fintype I] [DecidableEq I] (k : ℕ) (p : I → ℚ) (i : I) :=
  p i*stock p (univ.erase i) k / ((k+1:ℕ)*stock p univ (k+1))

/-- **Test one fresh label for membership in the retained batch.**
The new label is an independent draw from the same finite probability law.
The conditional inclusion probability of each name is the batch size times
its tag probability. Sum these inclusion probabilities with the fresh law's
weights. The cohort acceptance frequency and the tag of the fresh draw are
not needed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies independent choices.
The extra hit register is local. Defined here. -/
def hit {I : Type*} [Fintype I] [DecidableEq I] (k : ℕ) (p : I → ℚ) :=
  (k+1:ℕ)*∑ i,p i*tag k p i

private theorem posStock {I : Type*} (p : I → ℚ) (hp : ∀ i, 0 < p i) (U : Finset I) (k : ℕ)
    (bound : k ≤ U.card) : 0<stock p U k :=
  sum_pos (fun _ _ => prod_pos (fun i _ => hp i)) (powersetCard_nonempty.mpr bound)

/-- **Conditional tag probabilities preserve all pairwise strict orders and ties of the masses.**
For independent draws with positive rational weights on a finite alphabet,
retain a batch of positive size strictly smaller than the alphabet and tag
one position uniformly. Two names have equal tag rates exactly when their
weights are equal, and the larger tag rate belongs to the larger weight.
Normalization of the weights is not needed for this ordering identity.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies independent draws.
The exchange comparison is local. Proved here. -/
theorem order {I : Type*} [Fintype I] [DecidableEq I] (k : ℕ) (p : I → ℚ)
    (pos : ∀ i, 0 < p i) (room : k + 1 < Fintype.card I) (i j : I) :
    (tag k p i < tag k p j ↔ p i < p j) ∧ (tag k p i = tag k p j ↔ p i = p j) := by
  by_cases same : i=j; · subst j; simp
  let T:=(univ.erase i).erase j
  have jm : j ∈ (univ : Finset I).erase i := mem_erase.mpr ⟨Ne.symm same,mem_univ _⟩
  have im : i ∉ T := by simp [T]
  have off : j ∉ T := by simp [T]
  have a : univ.erase i=insert j T := (insert_erase jm).symm
  have b : univ.erase j=insert i T := by ext x; simp [T]; grind
  have size : k≤T.card := by dsimp [T]; rw [card_erase_of_mem jm]; simp; omega
  have z:=posStock p pos T k size; have den:=posStock p pos univ (k+1) (by simp; omega)
  have diff : p i*stock p (univ.erase i) k - p j*stock p (univ.erase j) k=
      (p i-p j)*stock p T k := by
    rw [a,b]; cases k with
    | zero => simp [stock]
    | succ k => rw [split p T j off k,split p T i im k]; ring
  dsimp only [tag]; rw [div_lt_div_iff_of_pos_right (by positivity),div_left_inj₀ (by positivity)]
  constructor
  · constructor <;> intro lt <;> by_contra! no <;> nlinarith [mul_nonneg (sub_nonneg.mpr no) z.le,
      mul_pos (sub_pos.mpr lt) z]
  · constructor
    · intro eq; have d : (p i-p j)*stock p T k=0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp d).resolve_right z.ne')
    · intro eq; have h : (p i-p j)*stock p T k=0 := by rw [eq,sub_self,zero_mul]
      exact sub_eq_zero.mp (diff.trans h)

private theorem plain {I : Type*} (p : I → ℚ) (U : Finset I) (a : ℚ) (same : ∀ i ∈ U, p i = a)
    (k : ℕ) : stock p U k=U.card.choose k*a^k := by
  dsimp [stock]; calc
    _ = ∑ _S ∈ U.powersetCard k,a^k := sum_congr rfl (fun S sm => by
      obtain ⟨sub,sz⟩:=mem_powersetCard.mp sm
      rw [prod_eq_pow_card (fun i m => same i (sub m)),sz])
    _ = _ := by simp [nsmul_eq_mul,card_powersetCard]

private theorem tagSum {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℚ) (k : Nat)
    (pos : ∀ i, 0 < p i) (room : k + 1 ≤ Fintype.card I) : ∑ i,tag k p i=1 := by
  classical
  let Z:=stock p univ (k+1); have zp : 0<Z := posStock _ pos _ _ (by simpa)
  have part i : p i*stock p (univ.erase i) k=
      ∑ S ∈ univ.powersetCard (k+1),if i ∈ S then ∏ j ∈ S,p j else 0 := by
    let T:=(univ : Finset I).erase i; have off : i ∉ T := by simp [T]
    have eq : (univ.powersetCard (k+1)).filter (fun S => i ∈ S)=
        (T.powersetCard k).image (insert i) := by
      ext S; simp only [mem_filter,mem_powersetCard,subset_univ,true_and,mem_image]; constructor
      · rintro ⟨sz,m⟩
        exact ⟨S.erase i,⟨(fun _ hx => mem_erase.mpr ⟨(mem_erase.mp hx).1,mem_univ _⟩),
          by rw [card_erase_of_mem m,sz]; omega⟩,insert_erase m⟩
      · rintro ⟨R,⟨sub,sz⟩,rfl⟩; have no : i ∉ R := fun m => off (sub m); simp [no,sz]
    rw [←sum_filter,eq,sum_image (by
      intro A am B bm h; have t:=congrArg (fun s : Finset I => s.erase i) h
      simpa [erase_insert (fun m => off ((mem_powersetCard.mp am).1 m)),
        erase_insert (fun m => off ((mem_powersetCard.mp bm).1 m))] using t)]
    dsimp [stock]; rw [mul_sum]; apply sum_congr rfl; intro S sm
    exact (prod_insert (fun m => off ((mem_powersetCard.mp sm).1 m))).symm
  have total : (∑ i,p i*stock p (univ.erase i) k)=(k+1:Nat)*Z := by
    simp_rw [part]; rw [sum_comm]; dsimp [Z,stock]; rw [mul_sum]; apply sum_congr rfl; intro S sm
    rw [←sum_filter,sum_const,nsmul_eq_mul]; simp [(mem_powersetCard.mp sm).2]
  dsimp [tag]; rw [←sum_div,total]; change ((k+1:Nat)*Z)/((k+1:Nat)*Z)=1; apply div_self; positivity

/-- **For each possible size the tag mass gives explicit candidate label probabilities.**
On N finite named labels take a strictly positive rational probability law.
Retain K independent draws conditioned on being distinct, where K is positive
and smaller than N. Designate one label and any other representative; every
two nondesignated labels must have equal tag frequencies. Write m for the
designated frequency. Then K times m is strictly below one. Set D equal to
N minus one plus N times m minus N times K times m. D is positive. Every
ordinary mass is (1 minus K times m) over D, and the distinguished mass is
m times (N minus K) over D. The fresh-hit probability times N equals K plus
K times the square of (N times m minus one) over D.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies independent samples.
The candidate-source formula is local. Proved here. -/
theorem parameters {I : Type*} [Fintype I] [DecidableEq I] (a b : I) (ab : a ≠ b)
    (s : I → ℚ) (j : ℕ) (pos : ∀ i, 0 < s i) (norm : ∑ i, s i = 1)
    (room : j + 1 < Fintype.card I) (flat : ∀ i k, i ≠ a → k ≠ a → tag j s i = tag j s k) :
    let N : ℚ := Fintype.card I
    let m := tag j s a
    let K : ℚ := j+1
    let D := N-1+N*m-N*K*m
    0<D ∧ 0<1-K*m ∧ s b=(1-K*m)/D ∧ s a=m*(N-K)/D ∧
      (∀ i,i≠a → s i=s b) ∧ N*hit j s=K+K*(N*m-1)^2/D := by
  classical
  intro N m K D; let T:=(univ : Finset I).erase a
  have sb:=pos b; have sa:=pos a
  have same i (ne : i≠a) : s i=s b :=
    (order j s pos room i b).2.mp (flat i b ne ab.symm)
  have total : s a+(N-1)*s b=1 := by
    have h:=sum_erase_add univ s (mem_univ a)
    rw [norm,sum_congr rfl (fun i im => same i (mem_erase.mp im).1),sum_const,nsmul_eq_mul] at h
    have npos : 0<Fintype.card I := by omega
    rw [card_erase_of_mem (mem_univ a),card_univ,Nat.cast_sub (by omega)] at h
    simp only [Nat.cast_one] at h; dsimp [N]; linarith
  have val r : stock s T r=T.card.choose r*(s b)^r :=
    plain s T _ (fun i im => same i (mem_erase.mp im).1) r
  have cz := posStock s pos T j (by dsimp [T]; simp; omega)
  have nz:=posStock s pos univ (j+1) (by simp; omega)
  have mean : m=tag j s a := rfl
  have mult : K*m*(stock s T (j+1)+s a*stock s T j)=s a*stock s T j := by
    have h:=(eq_div_iff (by positivity : ((j+1:Nat):ℚ)*stock s univ (j+1)≠0)).mp mean
    have merge:=split s T a (by simp [T]) j; rw [show insert a T=univ by simp [T]] at merge
    change m*(↑(j+1)*stock s univ (j+1))=s a*stock s T j at h
    rw [←merge]; dsimp only [K]; push_cast at h; linarith
  have rel : K*stock s T (j+1)=(N-K)*s b*stock s T j := by
    have room' : j≤T.card := by dsimp [T]; simp; omega
    have rel : (j+1)*T.card.choose (j+1)=(T.card-j)*T.card.choose j := by
      simpa [Nat.mul_comm] using Nat.choose_succ_right_eq T.card j
    have cardT : (T.card:ℚ)=N-1 := by
      dsimp [T,N]; rw [card_erase_of_mem (mem_univ a),card_univ,Nat.cast_sub (by omega)]; norm_num
    have scal : ((j+1:Nat):ℚ)*T.card.choose (j+1)=(↑(T.card-j):ℚ)*T.card.choose j := by
      exact_mod_cast rel
    rw [Nat.cast_sub room',cardT,Nat.cast_add,Nat.cast_one] at scal
    rw [val,val,pow_succ]; dsimp only [K]; linear_combination (s b^j*s b)*scal
  have key : m*(N-K)*s b=(1-K*m)*s a := by
    apply (mul_right_cancel₀ cz.ne'); linear_combination mult - m*rel
  have sizeN : 1<N := by dsimp [N]; exact_mod_cast (by omega : 1<Fintype.card I)
  have small : K<N := by dsimp [K,N]; exact_mod_cast room
  have kp : 0<K := by dsimp [K]; positivity
  have mp : 0<m := by rw [mean]; dsimp [tag]; exact div_pos (mul_pos sa cz) (by positivity)
  have live : 0<1-K*m := by
    by_contra! no; nlinarith [mul_pos (mul_pos mp (sub_pos.mpr small)) sb,
      mul_nonpos_of_nonpos_of_nonneg no sa.le]
  have coeff : D*s b=1-K*m := by dsimp [D]; linear_combination key+(1-K*m)*total
  have dp : 0<D := by by_contra! no; nlinarith [mul_nonpos_of_nonpos_of_nonneg no sb.le]
  have pa : D*s a=m*(N-K) := by dsimp [D]; linear_combination (N-1)*(-key)+m*(N-K)*total
  have rest := tagSum s j pos room.le
  have sumT : ∑ i ∈ T,tag j s i=1-m := by
    have h:=sum_erase_add univ (tag j s) (mem_univ a); rw [rest,←mean] at h; dsimp [T]; linarith
  have read : hit j s=K*(s a*m+s b*(1-m)) := by
    dsimp [hit]; rw [←sum_erase_add univ (fun i => s i*tag j s i) (mem_univ a)]
    have t : (∑ i ∈ T,s i*tag j s i)=s b*(1-m) := by
      rw [←sumT,mul_sum]; apply sum_congr rfl; intro i im; rw [same i (mem_erase.mp im).1]
    rw [show (∑ i ∈ univ.erase a,s i*tag j s i)=s b*(1-m) from t,←mean]
    dsimp only [K]; push_cast; ring
  refine ⟨dp,live,(eq_div_iff dp.ne').mpr (by linarith),?_,same,?_⟩
  · apply (eq_div_iff dp.ne').mpr; nlinarith
  · rw [read,←sub_eq_iff_eq_add',eq_div_iff dp.ne']
    calc _ = N*K*m*(D*s a)+N*K*(1-m)*(D*s b)-K*D := by ring
         _ = _ := by rw [pa,coeff]; dsimp only [D]; ring

/-- **One uniformly named tag and one fresh-hit probability determine the hidden batch size.**
On a known finite alphabet with at least two names, both candidate laws have
positive rational masses totaling one. Each independently drawn batch is
conditioned on no repeated names. Its unknown positive size is strictly
less than the alphabet size. Suppose the entire tag histograms agree and
all names other than a given distinguished one have equal tag probability.
Then the larger batch size has strictly larger conditional chance of a match
with a fresh independent draw. Equal fresh-hit readings identify the size
and all named masses. This includes a light distinguished name and the fully
uniform case. Neither batch acceptance probability is observed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies independent draws.
The anonymous-size calibration is local. Proved here. -/
theorem identify {I : Type*} [Fintype I] [DecidableEq I] (a b : I) (ab : a ≠ b) (p q : I → ℚ)
    (pp : ∀ i, 0 < p i) (qp : ∀ i, 0 < q i) (pn : ∑ i, p i = 1) (qn : ∑ i, q i = 1) (k l : ℕ)
    (kr : k + 1 < Fintype.card I) (lr : l + 1 < Fintype.card I) (obs : tag k p = tag l q)
    (flat : ∀ i j, i ≠ a → j ≠ a → tag k p i = tag k p j) :
    (k<l → hit k p<hit l q) ∧ (hit k p=hit l q → k=l ∧ p=q) := by
  classical
  let T:=(univ : Finset I).erase a; let N:ℚ:=Fintype.card I
  let m:=tag k p a
  let K:ℚ:=k+1; let L:ℚ:=l+1
  let D:=fun (v:ℚ) => N-1+N*m-N*v*m
  have facts:=parameters a b ab p k pp pn kr flat
  have other:=parameters a b ab q l qp qn lr (by rw [←obs]; exact flat)
  dsimp only at facts other; rw [←obs] at other
  obtain ⟨dp,_,pb,pa,peq,hp⟩:=facts; obtain ⟨dq,_,qb,qa,qeq,hq⟩:=other
  change N*hit k p=K+K*(N*m-1)^2/D K at hp
  change N*hit l q=L+L*(N*m-1)^2/D L at hq
  have np : 0<N := by dsimp [N]; exact_mod_cast (by omega : 0<Fintype.card I)
  have mp : 0<m := by
    dsimp [m,tag]; apply div_pos <;> positivity [posStock p pp T k (by dsimp [T]; simp; omega),
      posStock p pp univ (k+1) (by simp; omega),pp a]
  have inc (u v : ℚ) (small : 0<u) (lt : u<v) (up : 0<D v) (lo : 0<D u) :
      u+u*(N*m-1)^2/D u<v+v*(N*m-1)^2/D v := by
    have ant : D v≤D u := by
      dsimp [D]; nlinarith [mul_nonneg (mul_nonneg np.le (sub_nonneg.mpr lt.le)) mp.le]
    have h:=div_le_div_of_nonneg_left (mul_nonneg small.le (sq_nonneg (N*m-1))) up ant
    exact add_lt_add_of_lt_of_le lt (h.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right lt.le (sq_nonneg _)) up.le))
  have increasing : k<l → hit k p<hit l q := by
    intro kl; have i:=inc K L (by dsimp [K]; positivity)
      (by dsimp [K,L]; exact_mod_cast Nat.succ_lt_succ kl) dq dp
    rw [←hp,←hq] at i; exact lt_of_mul_lt_mul_left i np.le
  refine ⟨increasing,?_⟩; intro same
  have kl : k=l := by
    rcases lt_trichotomy k l with lt|eq|gt
    · exact False.elim ((increasing lt).ne same)
    · exact eq
    · have i:=inc L K (by dsimp [L]; positivity)
        (by dsimp [K,L]; exact_mod_cast Nat.succ_lt_succ gt) dp dq
      rw [←hp,←hq,same] at i; exact False.elim (lt_irrefl _ i)
  refine ⟨kl,?_⟩; subst l; funext i; by_cases eq : i=a
  · subst i; exact pa.trans qa.symm
  · exact (peq i eq).trans ((pb.trans qb.symm).trans (qeq i eq).symm)

end TagRepeat
