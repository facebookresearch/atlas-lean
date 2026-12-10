# Undergraduate materials science: processing, structure and properties

This teaching route follows **processing and composition → structure → properties** across metals, ceramics and polymers. It compares an introductory solid-state chemistry course with an independent undergraduate materials program, then connects their outcomes to canonical Atlas pages. It is a curriculum crosswalk, not a claim that one alloy calculation covers a materials degree. No Lean declaration is added by this guide.

## Programs and source conventions

- **MIT 3.091SC, Introduction to Solid State Chemistry, Fall 2010:** the [syllabus](https://ocw.mit.edu/courses/3-091sc-introduction-to-solid-state-chemistry-fall-2010/pages/syllabus/) supplies the chemistry foundation, composition conventions, bonding, crystals, defects, diffusion, polymers and phase diagrams. Session numbers below are the OCW session numbers. The recorded lectures/slides are from Fall 2009; the archived notes are August Witt's earlier course notes.
- **University of Cambridge, undergraduate Materials Science:** [Part IA, 2025–26 (archived September 22, 2026)](https://web.archive.org/web/20260922233859/https://www.msm.cam.ac.uk/ug-study/part-ia), especially A *Atomic Structure of Materials*, B *Materials for Devices*, C *Diffraction*, D *Microstructure*, E *Mechanical Behaviour of Materials*, F *Biomaterials* and G *Materials Under Extreme Conditions*. [Part IB, 2024–25 (archived September 19, 2025)](https://web.archive.org/web/20250919055408/https://www.msm.cam.ac.uk/ug-study/part-ib) adds A *Metals and Alloys* and D *Non-Metallic Materials*, including ways of defining and measuring polymer molar masses.
- Cambridge's [Engineering Tripos IA, 1P2 Materials, 2025–26 (archived April 19, 2026)](https://web.archive.org/web/20260419081230/https://teaching.eng.cam.ac.uk/content/engineering-tripos-part-ia-1p2-materials-2025-26) is a **supplement**, not a substitute for the independent Materials Science program. Its named sections connect bonding and microstructure to elasticity, plasticity, strengthening, fracture, fatigue and materials/process selection. Cambridge course letters and years below refer to these dated editions, not the current timetable.
- **DoITPoMS** is Cambridge's separate teaching library. Its exact sections below supply mathematical models; their presence in that library does not mean a Tripos syllabus explicitly names every formula.

MIT provides considerably less mechanical behavior than Cambridge. Conversely, its chemistry and quantitative composition sequence is useful preparation for the materials program. The route therefore adds Cambridge's structure–property and processing emphasis rather than presenting either program as a universal syllabus.

## Reading the coverage statuses

- **Proved:** the particular linked theorem has a proof in the audited library, under its stated hypotheses. This is not experimental validation or coverage of every phenomenon in the row.
- **Lean statement only:** a declaration states the result but defers its proof. No newly added page here is assigned this status.
- **Prose plan:** a precise Blueprint statement/model, without a credited Lean declaration. All new articles linked below have this status, not “proved.”
- **Verified gap:** no matching dedicated model/result was found within the source and graph audit recorded in the curriculum pull request. Generic algebra may still apply.
- **Not yet checked:** the outcome is pedagogically important, but coverage has not been established; it is not evidence of absence.

### Coverage scope

The coverage labels concern [the composition facade](../../Domains/MaterialsScience/Quantities/Composition.lean), the canonical [amount/composition implementation](../../PhyslibExt/Chemistry/Amounts/MolarMassComposition.lean), and the related materials models and roadmap pages cited below. They are not an exhaustive semantic audit of the repository or its dependencies. Revision-specific search scope, dependency pins and validation evidence belong to the [curriculum pull request](https://github.com/facebookresearch/atlas-lean/pull/16491), rather than to this teaching route.

The [two-isotope family](../../blueprint/roadmap/Chemistry/amounts-and-stoichiometry/amount-of-substance-and-molar-mass/two-isotope-weights-eq.md) supplies the two-endmember balance algebra. [Selection-score mixture uniqueness](../../blueprint/roadmap/Biology/detecting-selection/composite-selection-scores/mixture-weight-unique.md) concerns distinct functions, while [the Rachford–Rice flash plan](../../blueprint/roadmap/Chemistry/chemical-thermodynamics/equilibrium-stage-separations/flash-balance-and-the-rachford-rice-equation.md) uses mole balances and prescribed distribution coefficients. These are different applications of mixture reasoning, not reasons to duplicate the alloy balance result.

## Core crosswalk and teaching order

Read each row's **specific outcome** separately from the larger subject. A folder is a navigation aid, not proof of all its contents.

| Stage and assessable outcome | Syllabus location | Canonical coverage and limitations | Status |
|---|---|---|---|
| **1. Composition:** distinguish mass fraction, mole/atomic fraction and percentage; convert with positive molar masses | MIT syllabus objective “weight and/or atomic percentages”; Cambridge IA A and 1P2 *Microstructural Origin and Manipulation of Material Properties* | [Mass/mole-fraction round trip](../../blueprint/roadmap/Chemistry/amounts-and-stoichiometry/amount-of-substance-and-molar-mass/mass-fraction-mole-fraction-of-mass-frac.md), `Chemistry.Amounts.massFraction_moleFractionOfMassFraction_of_sum_eq_one`. The normalized nonnegative-vector theorem permits absent components; the [percentage facade](../../blueprint/roadmap/Chemistry/amounts-and-stoichiometry/arrhenius-coordinates-and-composition-percentage/wt-pct-at-pct.md) has stricter positivity hypotheses. | Proved, for the stated conversions |
| **1. Polymer composition:** distinguish chain-number weighting from mass weighting, including unequal chain lengths | MIT sessions 28 *Polymers: Structure & Composition* and 29; Cambridge IB D *Non-Metallic Materials*. MIT's session 28 explicitly includes polymerization index, not the two average-mass formulas | [Polymer molecular mass](../../blueprint/roadmap/Chemistry/amounts-and-stoichiometry/polymer-molecular-mass/README.md). Exact model source: DoITPoMS [*Molecular Weight*](https://www.doitpoms.ac.uk/tlplib/polymerbasics/mw.php), subsections *Number average molecular weight*, *Weight average molecular weight*, *Polydispersity Index*. | Prose plan, new |
| **2. Bonding:** relate an interatomic potential minimum and curvature to equilibrium separation and a local stiffness estimate; distinguish ionic, covalent and metallic pictures | MIT sessions 8–13; Cambridge IA A; 1P2 *Microstructural Origin and Manipulation…* | [Lennard–Jones curvature at the minimum](../../blueprint/roadmap/Physics/classical-mechanics/particles-and-oscillations/interatomic-pair-potentials/lennard-jones-second-deriv-at-min.md), `PairPotentials.lennardJones_second_deriv_at_min`; [bond modulus estimate](../../blueprint/roadmap/Physics/classical-mechanics/particles-and-oscillations/interatomic-pair-potentials/bond-modulus-estimate.md). A pair-potential estimate is not a universal constitutive law for metals, ceramics or polymers. | Proved curvature; broader bonding descriptions not yet checked |
| **2. Crystal structure:** count conventional FCC cells, compare packing and interpret density/interstitial geometry | MIT session 15 *Introduction to Crystallography*; Cambridge IA A and C; 1P2 density/packing objectives | [FCC points per conventional cell](../../blueprint/roadmap/Geometry/discrete-geometry/part-02/unit-cells-and-bravais-types/points-per-cell-face-centered-cubic.md), `Crystallography.BravaisLattice.pointsPerCell_faceCenteredCubic`; [FCC packing factor](../../blueprint/roadmap/Geometry/discrete-geometry/packings-and-coverings/crystal-packing-and-interstitial-holes/apf-fcc.md). Cell count is a lattice index, not a count of every boundary point in a closed cube. Use the existing [packing and interstitial-hole route](../../blueprint/roadmap/Geometry/discrete-geometry/packings-and-coverings/crystal-packing-and-interstitial-holes/README.md). | Proved, for these geometric models |
| **3. Point defects:** calculate a dilute equilibrium vacancy fraction, retaining the prefactor and a consistent energy basis | MIT [session 19, *Point & Line Defects*](https://ocw.mit.edu/courses/3-091sc-introduction-to-solid-state-chemistry-fall-2010/pages/crystalline-materials/19-point-and-line-defects/); Cambridge IA B on defects/ionic conductors | [Dilute vacancy equilibrium](../../blueprint/roadmap/Chemistry/chemical-thermodynamics/dilute-vacancy-equilibrium/README.md). Exact source: MIT [archived Notes #6](https://ocw.mit.edu/courses/3-091sc-introduction-to-solid-state-chemistry-fall-2010/128d0c6d4b746a7866e75600347e12cd_MIT3_091SCF09_aln06.pdf), equation (2). The source's exponential model is not an exact concentrated-defect lattice model. | Prose plan, new |
| **3. Diffusion:** combine Fick's first law with conservation; read the length/time scale of a constant-diffusivity profile | MIT session 24 *Diffusion*; Cambridge IB A *Metals and Alloys* | [Fick plus continuity implies the diffusion equation](../../blueprint/roadmap/Analysis/partial-differential-equations/heat-equation/fick-diffusion/fick-continuity-imply-diffusion.md), `CondensedMatter.Diffusion.fick_continuity_imply_diffusion`; [Gaussian total mass](../../blueprint/roadmap/Analysis/partial-differential-equations/heat-equation/fick-diffusion/gauss-mass.md). Keep differentiability, conservation, positive-time and constant-coefficient hypotheses; no variable-diffusivity generalization is claimed. | Proved |
| **4. Phase diagrams:** read a two-phase region and its fixed-temperature tie line; distinguish phase compositions from amounts | MIT sessions 33–35; Cambridge IA D *Microstructure* and IB A | [Capstone below](#capstone-read-an-alloy-tie-line), reusing the canonical two-isotope algebra. Mathematical source: [DoITPoMS *The Lever Rule*](https://www.doitpoms.ac.uk/tlplib/phase-diagrams/lever.php), both phase-fraction formulas on a weight-percent axis; MIT [session 34](https://ocw.mit.edu/courses/3-091sc-introduction-to-solid-state-chemistry-fall-2010/pages/solid-solutions/34-binary-phase-diagrams-complete-solubility/). | Proved balance algebra; endpoints are input data |
| **4. Transformations:** explain the competition between interfacial cost and bulk driving force; find the critical spherical nucleus | Cambridge IA D *Microstructure*, IA F *Biomaterials* (nucleation/growth), IB A *Metals and Alloys* | [Homogeneous nucleation](../../blueprint/roadmap/Chemistry/chemical-thermodynamics/homogeneous-nucleation/README.md). Exact source: DoITPoMS [*Nucleation and crystallization*](https://www.doitpoms.ac.uk/tlplib/biocrystal/nucleation.php), displayed work, critical-radius and barrier formulas. It is a constant-coefficient capillarity model, not a transformation-rate prediction. | Prose plan, new |
| **5. Mechanical response:** distinguish traction/stress from strain and from a constitutive relation | Cambridge IA E *Mechanical Behaviour of Materials*; 1P2 *Introductory Solid Mechanics and Stress Analysis* | [Cauchy stress, small strain and Mohr's circle](../../blueprint/roadmap/Physics/elasticity-and-structures/linear-elastostatics/cauchy-stress-small-strain-and-mohr-s-circle/README.md), in [StressStrain.lean](../../PhyslibExt/CondensedMatter/Elasticity/StressStrain.lean). The source does not itself supply a general Hooke law. Its true-stress conversion assumes uniaxial volume constancy. | Proved identities in the cited model; general constitutive coverage not yet checked |
| **5. Elastic stability and brittle failure:** separate positive small-strain energy from a fracture criterion | Cambridge IA E; 1P2 *Fracture and Fatigue of Materials, Friction and Wear* | [Positive isotropic elastic energy](../../blueprint/roadmap/Physics/elasticity-and-structures/isotropic-elastic-energy/elastic-energy-pos.md), `EarthScience.elastic_energy_pos`, for nonzero small strain and positive bulk/shear moduli; [Griffith energy balance](../../blueprint/roadmap/Physics/elasticity-and-structures/isotropic-elastic-energy/griffith-energy-balance-for-brittle-fracture.md) is a separate existing plan. | Proved energy result; prose plan for Griffith |
| **5. Polymer time dependence:** calculate stress relaxation in a spring–dashpot model and explain its limited regime | Cambridge IA E; IB D *Non-Metallic Materials*; 1P2 comparisons across material classes | [Held-strain Maxwell relaxation](../../blueprint/roadmap/Physics/elasticity-and-structures/viscoelasticity/maxwell-branch-energy-balance-and-held-strain-re/stress-eq-of-strain-held.md), `Viscoelasticity.MaxwellBranch.IsHistory.stress_eq_of_strain_held`, with positive modulus/viscosity and held-strain history. Exact model source: David Roylance, *Engineering Viscoelasticity* (2001), §4.1, equation (22), pp. 8–10, cited by the canonical module. | Proved model result |
| **6. Processing and design:** select heat treatment, forming or polymer processing using microstructure, strength, toughness and service conditions | Cambridge IA D/E/G; IB A/D; 1P2 *Materials in Design* | Integrative exercises below use the proved/planned models. Process maps, quantitative strengthening laws, fatigue life, ceramic Weibull reliability and selection indices have not been audited here. | Not yet checked; do not infer degree-wide coverage |

## Teaching sequence and assessment

1. **Composition before formulas.** Convert a binary composition between mole and mass bases using unequal molar masses. Verify normalization and a pure-component endpoint. Compare a polymer mixture with equal chain counts but unequal chain masses: the two averages must not be conflated.
2. **Structure before properties.** Draw a conventional metal FCC cell and an ionic ceramic's lattice plus motif. Count shared sites, compare density/packing and identify which predictions assume equal hard spheres. Relate a pair-potential curvature to a stiffness estimate, not to a complete solid constitutive law. For polymers, distinguish chain structure, distribution and crystallinity; crystallinity is not determined by an average molar mass alone.
3. **Processing changes structure.** Compare annealing times via the constant-diffusivity length scale and the role of thermal activation. Distinguish point defects from dislocations, grain boundaries and pores. The new vacancy model covers only one dilute equilibrium defect population; it does not prove a strengthening law.
4. **Equilibrium is not kinetics.** Read unary/binary diagrams, carry out the tie-line capstone, then contrast equilibrium amounts with nucleation barriers and diffusion-limited attainment. Cooling rate, heterogeneous nucleation and mobility can change the observed microstructure without changing the algebra of mass conservation.
5. **Structure changes properties.** Compare metal plastic flow, ceramic brittle failure and polymer relaxation. Use the existing stress/strain and Maxwell pages; do not claim a single pair potential or a Maxwell element predicts all three classes. An experimental stress–strain curve or micrograph is evidence to interpret, not a theorem produced by these models.
6. **Integrative design exercise.** Given a composition, a thermal history and a required service response, state what the models predict, which inputs must be measured, and which assumptions fail. Include one metal, one ceramic and one polymer. Grade the separation of equilibrium, kinetics and mechanical response, not just arithmetic.

## Capstone: read an alloy tie line

### Physical contract and route

At fixed temperature and pressure, suppose phases $\alpha$ and $\beta$ coexist with endpoint compositions $c_\alpha<c_\beta$. The bulk composition obeys $c_\alpha\le c_0\le c_\beta$. All three are **mass fractions of the same component**, on the same basis; assume a closed sample of positive total mass containing only these two phases. In fraction units $0\le c_\alpha<c_\beta\le1$.

Let $f_\alpha,f_\beta$ denote **phase mass fractions**, not their component concentrations. Normalization and conservation of that component give

$$
f_\alpha+f_\beta=1,
\qquad c_0=f_\alpha c_\alpha+f_\beta c_\beta.
$$

The reading route is [composition conventions](../../blueprint/roadmap/Chemistry/amounts-and-stoichiometry/amount-of-substance-and-molar-mass/README.md) → [weights from the mean](../../blueprint/roadmap/Chemistry/amounts-and-stoichiometry/amount-of-substance-and-molar-mass/two-isotope-weights-eq.md) → [existence](../../blueprint/roadmap/Chemistry/amounts-and-stoichiometry/amount-of-substance-and-molar-mass/two-isotope-mean-of-weights.md), [uniqueness](../../blueprint/roadmap/Chemistry/amounts-and-stoichiometry/amount-of-substance-and-molar-mass/two-isotope-weights-unique.md) and [nonnegativity](../../blueprint/roadmap/Chemistry/amounts-and-stoichiometry/amount-of-substance-and-molar-mass/two-isotope-weights-nonneg.md).

Despite the isotope names, [`Chemistry.Amounts.twoIsotope_weights_eq`](../../blueprint/roadmap/Chemistry/amounts-and-stoichiometry/amount-of-substance-and-molar-mass/two-isotope-weights-eq.md), [`twoIsotope_mean_of_weights`](../../blueprint/roadmap/Chemistry/amounts-and-stoichiometry/amount-of-substance-and-molar-mass/two-isotope-mean-of-weights.md), [`twoIsotope_weights_unique`](../../blueprint/roadmap/Chemistry/amounts-and-stoichiometry/amount-of-substance-and-molar-mass/two-isotope-weights-unique.md) and [`twoIsotope_weights_nonneg`](../../blueprint/roadmap/Chemistry/amounts-and-stoichiometry/amount-of-substance-and-molar-mass/two-isotope-weights-nonneg.md) are algebraic statements about real numbers. Instantiate

$$
m_1=c_\beta,\quad m_2=c_\alpha,\quad \mu=c_0,
\qquad w_1=f_\beta,\quad w_2=f_\alpha.
$$

This swaps the order of the phases to make $m_1-m_2=c_\beta-c_\alpha>0$. Commutativity puts the physical balance into the theorem's order. No assertion about isotope physics or atom-number weighting is imported: the **mass balance above** supplies the physical interpretation.

### Derivation, existence, uniqueness and bounds

Substitute $f_\alpha=1-f_\beta$ into the balance:

$$
c_0=c_\alpha+f_\beta(c_\beta-c_\alpha).
$$

Division by the strictly positive endpoint separation gives

$$
f_\beta=\frac{c_0-c_\alpha}{c_\beta-c_\alpha},
\qquad
f_\alpha=\frac{c_\beta-c_0}{c_\beta-c_\alpha}.
$$

`twoIsotope_weights_eq` gives these formulas for any solution, so there can be at most one. `twoIsotope_mean_of_weights` verifies normalization and balance for the displayed candidate; `twoIsotope_weights_unique` also states uniqueness directly. `twoIsotope_weights_nonneg` applies because $c_\alpha\le c_0\le c_\beta$; normalization then gives the upper bounds:

$$
0\le f_\alpha\le1,\qquad 0\le f_\beta\le1.
$$

At $c_0=c_\alpha$, $(f_\alpha,f_\beta)=(1,0)$; at $c_0=c_\beta$, $(f_\alpha,f_\beta)=(0,1)$. In the strict interior, both fractions lie strictly between zero and one. These endpoint and upper-bound observations are elementary consequences of the existing formulas, not new credited theorems.

### Worked example: 35 wt% between 20 and 80 wt%

Use either $0.35,0.20,0.80$ or **all three** numerical percentages $35,20,80$; the common factor of 100 cancels. Here

$$
f_\alpha=\frac{80-35}{80-20}=\frac{45}{60}=\frac34=0.75,
\qquad
f_\beta=\frac{35-20}{80-20}=\frac{15}{60}=\frac14=0.25.
$$

For a 100 g sample, 75 g of $\alpha$ contains $75(0.20)=15$ g of the component and 25 g of $\beta$ contains $25(0.80)=20$ g. Their sum is 35 g: **75% $\alpha$, 25% $\beta$ by mass**. This is an illustration derived here, not a numerical example quoted from MIT.

### What the lever rule does not establish

- **Equilibrium endpoints:** the phase compositions must come from a valid phase diagram or a thermodynamic equilibrium calculation at the specified temperature and pressure. Mass balance alone cannot locate a solidus, liquidus or solvus, prove phase coexistence, or supply chemical-potential equality. The existing [phase-rule counting identity](../../blueprint/roadmap/EarthScience/not-yet-classified/phase-rule/phase-rule-variable-count.md) also does not prove equilibrium existence.
- **Volume fractions:** if positive phase densities $\rho_\alpha,\rho_\beta$ are known and phase volumes add, the volume fraction is $v_\alpha=(f_\alpha/\rho_\alpha)/(f_\alpha/\rho_\alpha+f_\beta/\rho_\beta)$, not generally $f_\alpha$. The extra density/volume assumptions are separate from the tie-line calculation.
- **Coincident endpoints:** when $c_\alpha=c_\beta=c$, the denominator vanishes. If $c_0=c$, every nonnegative normalized phase split satisfies the same balance; if $c_0\ne c$, none does. There is no uniquely determined split to recover by division.
- **Outside the tie line:** a bulk composition outside the endpoint interval yields a negative formal fraction, indicating that this two-phase balance model with those endpoints cannot describe the sample.
- **Kinetics or microstructure:** the calculation does not predict grain size, morphology, diffusion time, nucleation rate, strengthening or whether a quenched sample has reached equilibrium.

### Source precision

MIT [session 34, *Binary Phase Diagrams: Complete Solubility*](https://ocw.mit.edu/courses/3-091sc-introduction-to-solid-state-chemistry-fall-2010/pages/solid-solutions/34-binary-phase-diagrams-complete-solubility/) assigns [archived Notes #10](https://ocw.mit.edu/courses/3-091sc-introduction-to-solid-state-chemistry-fall-2010/8561973350a2e44d7ee4e8304272c56f_MIT3_091SCF09_aln10.pdf), Part B §5 *Interpretation of Phase Diagrams*, Rule 2 *The Lever Rule*, pp. 16–17; Figure 7 on p. 15 supplies the wt% axis. The printed liquid-fraction line on p. 17 repeats the denominator segment in the numerator; use mass balance and the two correct formulas in DoITPoMS [*The Lever Rule*](https://www.doitpoms.ac.uk/tlplib/phase-diagrams/lever.php), not that typographical error. MIT's lecture slides also contain volume-percent examples, so their basis must not be silently transferred to this capstone. Uniqueness, bounds and degenerate cases above are derived consequences, not quotations from the lecture.

## Short graduate bridge

Multicomponent equilibrium needs a thermodynamic model of chemical potentials, stable phase selection and constrained minimization; computational phase diagrams additionally need assessed free-energy data and numerical methods. The existing [Rachford–Rice plan](../../blueprint/roadmap/Chemistry/chemical-thermodynamics/equilibrium-stage-separations/flash-balance-and-the-rachford-rice-equation.md) is a limited bridge with prescribed distribution coefficients, not a general alloy equilibrium solver. Ternary/multicomponent tie simplices, CALPHAD assessment and computational phase-diagram algorithms are **not yet checked** here and are not prerequisites for the undergraduate capstone.

## Outstanding coverage

- The new polymer, vacancy and nucleation pages are **prose plans**. Their formulation and source audit are not Lean statements or proofs.
- A dedicated Schmid resolved-shear projection model is a **verified gap within the audit scope recorded in the curriculum pull request**. DoITPoMS [*Slip geometry*](https://www.doitpoms.ac.uk/tlplib/slip/slip_geometry.php) supplies the source; existing general traction/projection identities should be checked before any future declaration is proposed.
- General slip/strengthening laws, phase-transformation time–temperature curves, heterogeneous nucleation, nonconstant diffusivity, processing maps, fatigue, ceramic reliability, polymer crystallinity inference and data-driven selection are **not yet checked**, not asserted missing throughout Atlas.
- Existing crystallography, diffusion, elastic-energy and Maxwell results are reused in their current Geometry, Analysis and Physics subjects. No research-level polymer-chain project is duplicated, and no new “MaterialsScience” roadmap root is created.
