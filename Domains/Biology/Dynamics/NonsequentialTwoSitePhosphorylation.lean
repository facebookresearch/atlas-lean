/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Nonsequential two-site phosphorylation

A substrate with two phosphorylation sites is modified in any order by a kinase `E` and a
phosphatase `F`. The network has twelve dynamic species (`Species`): the four phosphoforms,
the free enzymes and six enzyme–substrate complexes (`Intermediate`). Each complex forms
reversibly and breaks down through distributive catalytic steps (`CatalyticStep`), with one
optional processive step per enzyme (`Reaction.processiveE`, `Reaction.processiveF`); the
active reactions (`ActiveReaction`) give the network (`network`). Total substrate, kinase
and phosphatase (`substrateTotal`, `kinaseTotal`, `phosphataseTotal`) are conserved:
`nonsequentialTwoSitePhosphorylation` counts the species, intermediates, catalytic steps and
active reactions, shows the three totals annihilate the stoichiometric subspace, and shows
they have zero rate of change under the mass-action vector field for positive rate
constants at every nonnegative concentration.

## References

* Arjun Kumar Manrai and Jeremy Gunawardena, "The geometry of multisite phosphorylation",
  Biophysical Journal 95(12) (2008), 5533–5543, Fig. 1 legend and "The nonsequential
  model", https://doi.org/10.1529/biophysj.108.140632.
-/

@[expose] public section

namespace WantedExt.Biology.NonsequentialTwoSitePhosphorylationWanted

open MathlibExt.Biology.Dynamics.ComplexBalanced

/-- The twelve dynamic species of the network: the phosphoforms `S00`, `S01`, `S10`, `S11`,
the free kinase `E` and phosphatase `F`, and the enzyme–substrate complexes `ES00`, `ES01`,
`ES10`, `FS11`, `FS01`, `FS10`. The two digits of each substrate label mark its phosphorylated
sites, with `1` meaning phosphorylated. ATP, ADP and inorganic phosphate are held constant
externally and are absent from the dynamic species. -/
inductive Species
  | s00 | s01 | s10 | s11 | e | f
  | es00 | es01 | es10 | fs11 | fs01 | fs10
  deriving DecidableEq

instance : Fintype Species where
  elems := {.s00, .s01, .s10, .s11, .e, .f, .es00, .es01, .es10, .fs11, .fs01, .fs10}
  complete s := by cases s <;> simp

/-- One intermediate for each eligible enzyme–substrate pair. -/
inductive Intermediate
  | es00 | es01 | es10 | fs11 | fs01 | fs10
  deriving DecidableEq

instance : Fintype Intermediate where
  elems := {.es00, .es01, .es10, .fs11, .fs01, .fs10}
  complete i := by cases i <;> simp

def boundSpecies : Intermediate → Species
  | .es00 => .es00
  | .es01 => .es01
  | .es10 => .es10
  | .fs11 => .fs11
  | .fs01 => .fs01
  | .fs10 => .fs10

def enzyme : Intermediate → Species
  | .es00 | .es01 | .es10 => .e
  | .fs11 | .fs01 | .fs10 => .f

def substrate : Intermediate → Species
  | .es00 => .s00
  | .es01 | .fs01 => .s01
  | .es10 | .fs10 => .s10
  | .fs11 => .s11

/-- All single-site conversions, allowing either order of modification. -/
inductive CatalyticStep
  | e00_01 | e00_10 | e01_11 | e10_11
  | f11_01 | f11_10 | f01_00 | f10_00
  deriving DecidableEq

instance : Fintype CatalyticStep where
  elems := {.e00_01, .e00_10, .e01_11, .e10_11, .f11_01, .f11_10, .f01_00, .f10_00}
  complete c := by cases c <;> simp

def catalyticIntermediate : CatalyticStep → Intermediate
  | .e00_01 | .e00_10 => .es00
  | .e01_11 => .es01
  | .e10_11 => .es10
  | .f11_01 | .f11_10 => .fs11
  | .f01_00 => .fs01
  | .f10_00 => .fs10

def catalyticProduct : CatalyticStep → Species
  | .e00_01 | .f11_01 => .s01
  | .e00_10 | .f11_10 => .s10
  | .e01_11 | .e10_11 => .s11
  | .f01_00 | .f10_00 => .s00

/-- Association and breakup are indexed by the shared intermediate; catalysis is
indexed by its product. The two processive steps reuse the same intermediates. -/
inductive Reaction
  | association (i : Intermediate)
  | breakup (i : Intermediate)
  | catalysis (c : CatalyticStep)
  | processiveE | processiveF
  deriving DecidableEq

instance : Fintype Reaction where
  elems := Finset.univ.image Reaction.association ∪ Finset.univ.image Reaction.breakup ∪
    Finset.univ.image Reaction.catalysis ∪ {.processiveE, .processiveF}
  complete r := by cases r <;> simp

def enabled (processiveE processiveF : Bool) : Reaction → Prop
  | .processiveE => processiveE = true
  | .processiveF => processiveF = true
  | _ => True

instance (processiveE processiveF : Bool) : DecidablePred (enabled processiveE processiveF) :=
  fun r => by cases r <;> dsimp [enabled] <;> infer_instance

abbrev ActiveReaction (processiveE processiveF : Bool) :=
  {r : Reaction // enabled processiveE processiveF r}

def molecule (s : Species) : Species → ℕ :=
  fun t => if t = s then 1 else 0

def freePair (i : Intermediate) : Species → ℕ :=
  fun s => molecule (enzyme i) s + molecule (substrate i) s

def reactionSource : Reaction → Species → ℕ
  | .association i => freePair i
  | .breakup i => molecule (boundSpecies i)
  | .catalysis c => molecule (boundSpecies (catalyticIntermediate c))
  | .processiveE => molecule .es00
  | .processiveF => molecule .fs11

def reactionProduct : Reaction → Species → ℕ
  | .association i => molecule (boundSpecies i)
  | .breakup i => freePair i
  | .catalysis c => fun s =>
      molecule (enzyme (catalyticIntermediate c)) s + molecule (catalyticProduct c) s
  | .processiveE => fun s => molecule .e s + molecule .s11 s
  | .processiveF => fun s => molecule .f s + molecule .s00 s

def network (processiveE processiveF : Bool) :
    ReactionNetwork Species (ActiveReaction processiveE processiveF) where
  src r := reactionSource r.val
  prod r := reactionProduct r.val

/-- Free substrate plus substrate bound in all six intermediates. -/
def substrateTotal (x : Species → ℝ) : ℝ :=
  x .s00 + x .s01 + x .s10 + x .s11 +
    x .es00 + x .es01 + x .es10 + x .fs11 + x .fs01 + x .fs10

def kinaseTotal (x : Species → ℝ) : ℝ :=
  x .e + x .es00 + x .es01 + x .es10

def phosphataseTotal (x : Species → ℝ) : ℝ :=
  x .f + x .fs11 + x .fs01 + x .fs10

/-- The source complex of each network reaction is its reaction source. -/
private theorem network_src (processiveE processiveF : Bool)
    (r : ActiveReaction processiveE processiveF) :
    (network processiveE processiveF).src r = reactionSource r.val := rfl

/-- The product complex of each network reaction is its reaction product. -/
private theorem network_prod (processiveE processiveF : Bool)
    (r : ActiveReaction processiveE processiveF) :
    (network processiveE processiveF).prod r = reactionProduct r.val := rfl

/-- A reaction displacement preserves the three totals when its product complex and its
source complex carry equal total substrate, kinase and phosphatase counts. -/
private theorem balances_of_counts (P S : Species → ℕ)
    (hsub : P .s00 + P .s01 + P .s10 + P .s11 + P .es00 + P .es01 + P .es10 +
      P .fs11 + P .fs01 + P .fs10 =
      S .s00 + S .s01 + S .s10 + S .s11 + S .es00 + S .es01 + S .es10 +
      S .fs11 + S .fs01 + S .fs10)
    (hkin : P .e + P .es00 + P .es01 + P .es10 = S .e + S .es00 + S .es01 + S .es10)
    (hphos : P .f + P .fs11 + P .fs01 + P .fs10 = S .f + S .fs11 + S .fs01 + S .fs10) :
    substrateTotal (fun s => (P s : ℝ) - (S s : ℝ)) = 0 ∧
    kinaseTotal (fun s => (P s : ℝ) - (S s : ℝ)) = 0 ∧
    phosphataseTotal (fun s => (P s : ℝ) - (S s : ℝ)) = 0 := by
  have hsub' := congrArg (Nat.cast (R := ℝ)) hsub
  have hkin' := congrArg (Nat.cast (R := ℝ)) hkin
  have hphos' := congrArg (Nat.cast (R := ℝ)) hphos
  push_cast at hsub' hkin' hphos'
  simp only [substrateTotal, kinaseTotal, phosphataseTotal]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination hsub'
  · linear_combination hkin'
  · linear_combination hphos'

/-- Every reaction displacement preserves the three totals: each reaction carries equal
total substrate, kinase and phosphatase counts in its product and source complexes. -/
private theorem reaction_balances (r : Reaction) :
    substrateTotal (fun s => ((reactionProduct r s : ℝ) - (reactionSource r s : ℝ))) = 0 ∧
    kinaseTotal (fun s => ((reactionProduct r s : ℝ) - (reactionSource r s : ℝ))) = 0 ∧
    phosphataseTotal (fun s => ((reactionProduct r s : ℝ) - (reactionSource r s : ℝ))) = 0 := by
  cases r with
  | association i => cases i <;> apply balances_of_counts <;> decide
  | breakup i => cases i <;> apply balances_of_counts <;> decide
  | catalysis c => cases c <;> apply balances_of_counts <;> decide
  | processiveE => apply balances_of_counts <;> decide
  | processiveF => apply balances_of_counts <;> decide

/-- The three totals annihilate the stoichiometric subspace, by induction over the span
with `reaction_balances` for the generators. -/
private theorem conserved_on_span (processiveE processiveF : Bool) (v : Species → ℝ)
    (hv : v ∈ (network processiveE processiveF).stoichiometricSubspace) :
    substrateTotal v = 0 ∧ kinaseTotal v = 0 ∧ phosphataseTotal v = 0 := by
  simp only [ReactionNetwork.stoichiometricSubspace] at hv
  induction hv using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨r, rfl⟩ := hy
    simp only [network_src, network_prod]
    exact reaction_balances r.val
  | zero => simp [substrateTotal, kinaseTotal, phosphataseTotal]
  | add x y _ _ h1 h2 =>
    simp only [substrateTotal, kinaseTotal, phosphataseTotal, Pi.add_apply] at h1 h2 ⊢
    obtain ⟨hsx, hkx, hpx⟩ := h1
    obtain ⟨hsy, hky, hpy⟩ := h2
    exact ⟨by linear_combination hsx + hsy, by linear_combination hkx + hky,
      by linear_combination hpx + hpy⟩
  | smul a x _ h =>
    simp only [substrateTotal, kinaseTotal, phosphataseTotal, Pi.smul_apply, smul_eq_mul] at h ⊢
    obtain ⟨hs, hk, hp⟩ := h
    exact ⟨by linear_combination a * hs, by linear_combination a * hk,
      by linear_combination a * hp⟩

/-- The nonsequential two-site phosphorylation network has twelve dynamic species,
six association rates, six breakup rates and eight distributive catalytic rates.
Each processive enzyme adds one catalytic rate and no intermediate: kinase adds
`ES00 → E + S11`, and phosphatase adds `FS11 → F + S00`.
The rate constants are positive and the kinetics are mass action. Total substrate,
kinase and phosphatase, including their bound forms, annihilate the stoichiometric
subspace and have zero instantaneous rates of change at every nonnegative concentration.
ATP, ADP and inorganic phosphate are maintained externally at constant levels.

Source: Arjun Kumar Manrai and Jeremy Gunawardena, "The geometry of multisite
phosphorylation", Biophysical Journal 95(12) (2008), 5533–5543, Fig. 1 legend and
"The nonsequential model", https://doi.org/10.1529/biophysj.108.140632. The paper gives the reaction
scheme and conservation of the three totals along trajectories. Their vanishing on the full
stoichiometric subspace is derived here from the reaction vectors. -/
public theorem nonsequentialTwoSitePhosphorylation
    (processiveE processiveF : Bool)
    (k : ActiveReaction processiveE processiveF → ℝ) (hk : ∀ r, 0 < k r)
    (x : Species → ℝ) (hx : ∀ s, 0 ≤ x s) :
    Fintype.card Species = 12 ∧
    Fintype.card Intermediate = 6 ∧
    Fintype.card CatalyticStep = 8 ∧
    Fintype.card (ActiveReaction processiveE processiveF) =
      20 + (if processiveE then 1 else 0) + (if processiveF then 1 else 0) ∧
    (∀ v ∈ (network processiveE processiveF).stoichiometricSubspace,
      substrateTotal v = 0 ∧ kinaseTotal v = 0 ∧ phosphataseTotal v = 0) ∧
    (let velocity := (network processiveE processiveF).massActionField k x
     substrateTotal velocity = 0 ∧ kinaseTotal velocity = 0 ∧ phosphataseTotal velocity = 0) := by
  have _ := hk
  have _ := hx
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_⟩
  · cases processiveE <;> cases processiveF <;> decide
  · exact fun v hv => conserved_on_span processiveE processiveF v hv
  · have hmem : (network processiveE processiveF).massActionField k x ∈
        (network processiveE processiveF).stoichiometricSubspace := by
      have hrewrite : (network processiveE processiveF).massActionField k x =
          ∑ r, (k r * ∏ s', x s' ^ (network processiveE processiveF).src r s') •
            (fun s => ((network processiveE processiveF).prod r s : ℝ) -
              (network processiveE processiveF).src r s) := by
        funext s
        simp only [ReactionNetwork.massActionField, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul]
      rw [hrewrite]
      apply Submodule.sum_smul_mem
      intro r _
      apply Submodule.subset_span
      exact ⟨r, rfl⟩
    exact conserved_on_span processiveE processiveF _ hmem

end WantedExt.Biology.NonsequentialTwoSitePhosphorylationWanted
