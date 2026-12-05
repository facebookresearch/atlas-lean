# Undergraduate civil and environmental engineering

An eight-semester route through civil and environmental engineering. Start by measuring a volume and drawing a free-body diagram. Build toward predicting how a beam, a soil layer or a flow responds, then decide which quantities matter when choosing between designs. The route ends in a highway pavement and stormwater decision, [the civil and environmental capstone](civil-environmental-highway-capstone.md), built on [highway runoff monitoring](README.md).

Prerequisites: high-school algebra and trigonometry. Begin chemistry and calculus in semester 1, and take mechanics and calculus II by semester 2. In semester 3, study probability, multivariable calculus and differential equations alongside mechanics of materials; learn partial derivatives and variance before the uncertainty lab. This is a teaching guide and reading map, not an accreditation claim or a design manual. The semester problems use idealized teaching data; the final capstone starts with a published field record. A link supplies a reading, not a claim that a laboratory or design decision has a formal proof.

## Why this core

Two public programs anchor the focus areas and courses below:

- **University of Illinois Urbana-Champaign, [Civil Engineering BS, 2026–2027 Course Catalog](https://catalog.illinois.edu/undergraduate/engineering/civil-engineering-bs/).** Its seven focus areas are construction engineering and management, construction materials, environmental engineering and science, geotechnical engineering, water resources engineering and science, structural engineering, and transportation engineering. Each appears below; this guide does not reproduce the catalog’s specialization requirements.
- **Cornell University, [Environmental Engineering BS](https://www.engineering.cornell.edu/cee/degree/environmental-engineering-bs-requirements/), program overview consulted December 3, 2026.** Its required major courses include uncertainty analysis, engineering economics and management, fluid mechanics, environmental quality engineering and environmental systems analysis and a laboratory course. Its design and elective requirements also specify a capstone and engineering communication. These justify the uncertainty thread, the economics semester, the treatment and air semester, and the written decision memo.

Neither program prescribes this exact sequence. Ordering and problems are this guide's.

## What changes from year to year

1. **Semesters 1–2: account.** Units, boundaries, free-body diagrams, conservation ledgers.
2. **Semesters 3–4: model one element.** Beam, pipe, channel, measured quantity with uncertainty.
3. **Semesters 5–6: couple elements.** Soil and water, catchment and channel, traffic stream.
4. **Semesters 7–8: decide.** Treatment trains, schedules, life-cycle cost, and a defended recommendation.

Supporting courses run alongside the sequence: semester 1 includes engineering graphics and design, calculus I and general chemistry with lab; semester 2 adds mechanics, calculus II and introductory ecology. Semester 3 pairs mechanics of materials with dynamics, linear algebra, multivariable calculus, differential equations and uncertainty, with the quantitative courses begun earlier as needed. Take thermodynamics and an earth science course by semester 4, before applying energy balances and soil models. Use scientific computing across the sequence to plot measurements and test limiting cases. Use a field notebook in year one, graph data with units in year two, and report uncertainty and model limitations in every upper-level lab. General education and local degree requirements are outside this map.

## Semester sequence

| Semester | Focus | Prerequisites | Atlas reading | Laboratory or measurement |
|---|---|---|---|---|
| 1 | Units, measurement, mass balance | Algebra | [Engineering dimensions and unit conversions](../../../../Physics/quantities-and-measurement/engineering-isq-dimensions-and-unit-conversions/README.md); [catchment volume](../catchment-budgets-in-depth-and-volume-units/catchment-volume.md) | [Survey a closed level loop](../../../geophysical-data-and-inversion/coordinates-mapping-and-surveying/differential-leveling-run.md); repeat area and flow measurements |
| 2 | Statics | Semester 1, calculus I | [Method-of-joints balance](../../../../Physics/elasticity-and-structures/truss-equilibrium-load-envelopes-and-load-infere/joint-balance.md); [resultant of a linear pressure](../../../../Physics/fluid-mechanics/resultant-of-a-linear-pressure-distribution/linear-pressure-force-eq.md); [hydrostatic pressure](../../../../Physics/fluid-mechanics/hydrostatic-pressure-in-a-fluid-column/README.md) | Force table, model truss |
| 3 | Structural mechanics, construction materials, uncertainty | Statics, calculus II | [Maximum moment](../../../../Physics/elasticity-and-structures/euler-bernoulli-beam-under-uniform-load/uniform-beam-moment-midpoint-max.md); [mid-span deflection](../../../../Physics/elasticity-and-structures/euler-bernoulli-beam-under-uniform-load/uniform-load-deflection-midpoint.md); [column buckling](../../../../Physics/elasticity-and-structures/column-buckling/README.md); [uncorrelated uncertainty propagation](../../../../Physics/quantities-and-measurement/propagation-of-measurement-uncertainty/measurement-function-linearized-variance-3.md) | [Strain-gauge calibration](../../../../Physics/quantities-and-measurement/strain-gauge-calibration-and-its-covariance/README.md) on a loaded beam; compare stress–strain and aggregate grading data |
| 4 | Fluid mechanics and hydraulics | Semester 3, differential equations | [Bernoulli along a streamline](../../../../Physics/fluid-mechanics/bernoulli-s-theorem-along-a-streamline/bernoulli-along-streamline.md); [Darcy–Weisbach in flow-rate form](../../../../Physics/fluid-mechanics/guarded-darcy-friction-loss-and-its-dissipated-p/darcy-weisbach-eq.md); [pipe-flow networks](../../../../Physics/fluid-mechanics/pipe-flow-networks/README.md); [Manning discharge](../manning-s-equation/manning-discharge.md); [critical depth](../specific-energy-and-critical-depth-in-open-chann/README.md); [hydraulic jump](../hydraulic-jump/README.md) | Flume: discharge, depth, jump |
| 5 | Soil mechanics and foundations | Semesters 2–4 | [Soil phase relations](../../part-02/soil-phase-relations/README.md); [layered effective stress](../../part-02/effective-stress-profiles-in-layered-soil/layered-effective-stress-on-layer.md); [Terzaghi consolidation](../../part-02/terzaghi-consolidation/README.md); [Rankine active pressure](../../part-02/rankine-earth-pressure/rankine-active-pressure.md); [kern rule for footings](../../../../Physics/elasticity-and-structures/kern-condition-iff.md); [infinite-slope safety ratio](../../part-02/infinite-slope-stability/infinite-slope-safety-ratio.md) | Water content, unit weight, void ratio |
| 6 | Water resources and transportation | Semester 4, probability | [Unit hydrograph](../unit-hydrograph/README.md); [exceedance in n years](../flood-frequency-and-return-period/at-least-one-exceedance-prob.md); [Muskingum routing](../muskingum-flood-routing/README.md); [sequent-peak storage](../reservoir-storage-capacity-by-the-sequent-peak-m/README.md); [traffic capacity](../../../../Physics/not-yet-classified/part-01/cell-transmission/capacity.md); [cell transmission](../../../../Physics/not-yet-classified/part-01/cell-transmission/README.md); [accessibility](../../../../Economics/inventory-transport-and-spatial-models/cumulative-opportunity-accessibility/README.md) | Rain gauge and stage record; traffic count |
| 7 | Environmental chemistry, treatment, air and waste | Chemistry, semester 4 | [Carbonate species](../../../../Chemistry/solutions-and-aqueous-equilibria/carbonate-speciation-and-alkalinity/carbonate-species-sum.md); [Henry's law](../../../../Chemistry/solutions-and-aqueous-equilibria/henry-s-law/README.md); [stirred-tank steady state](../../../../Chemistry/chemical-kinetics/continuous-stirred-tank-reactor/cstr-steady-state.md); [plug-flow reactors](../../../../Chemistry/chemical-kinetics/plug-flow-reactor/README.md); [ideal settler](../../../../Physics/fluid-mechanics/filtration-and-sedimentation/capture-in-an-ideal-settler.md); [Streeter–Phelps deficit](../streeter-phelps-oxygen-deficit/oxygen-deficit-has-deriv-at.md); [ventilation equilibrium](../../../../Physics/not-yet-classified/part-09/ventilation-balance/ventilation-equilibrium.md); [nonnegative material stocks](../../../../Economics/inventory-transport-and-spatial-models/urban-stock-nonneg-of-outgoing-le.md) | pH, alkalinity, tracer test |
| 8 | Construction, economics, management; capstone | All above | [Critical-path scheduling](../../../../GraphTheory/directed-graphs/critical-path-scheduling-on-activity-networks/README.md); [NPV and IRR](../../../../Economics/interest-theory-and-fixed-income/net-present-value-and-internal-rate-of-return/npv-pos-iff-lt-irr.md); [real and nominal values](../../../../Economics/interest-theory-and-fixed-income/real-and-nominal-present-values/README.md); [failure margins](../../../../Probability/nonparametric-survival/reliability-and-monitoring/fracture-fatigue-damage-and-failure-margins/README.md) | Capstone monitoring data review |

## Assessed problems and solutions

All values are teaching data.

**Semester 1: volume and measurement.** 25 mm of rain falls on a 2.0 km² catchment. Volume is area times depth: 2.0 × 10⁶ m² × 0.025 m = 5.0 × 10⁴ m³. In the [surveying lab](../../../geophysical-data-and-inversion/coordinates-mapping-and-surveying/README.md), distinguish a repeatable reading from a correctly referenced elevation.

**Semester 2: force equilibrium.** A symmetric two-member truss carries P = 10 kN at its apex; each member makes 30° with the horizontal. The two members join the loaded apex to supports below it. Take tension positive. Vertical balance at the apex: −2N sin 30° − P = 0, so N = −10 kN, a 10 kN compression in each member. Horizontal balance holds by symmetry. For a separate hydrostatic check, take a vertical wall with water on one side; use gauge pressure relative to the atmosphere on the other side. A 3 m water depth on a 1 m wide wall, with p = γw z and γw = 9.81 kN/m³: F = 1 × 9.81 × (3² − 0²)/2 = 44.1 kN, acting 2 m below the surface.

**Semester 3: beam and stress.** A simply supported beam spans L = 6 m under w = 12 kN/m, with EI = 2.0 × 10⁴ kN·m² and constant section modulus 5.0 × 10⁻⁴ m³. Maximum moment wL²/8 = 54 kN·m at mid-span. Mid-span deflection 5wL⁴/(384 EI) = 0.0101 m. Extreme-fiber stress 54/(5.0 × 10⁻⁴) = 1.08 × 10⁵ kPa = 108 MPa. Assume a homogeneous, symmetric, prismatic beam in linearly elastic bending about a principal axis with small deflections. The [flexure formula](https://eng.libretexts.org/Bookshelves/Mechanical_Engineering/Strength_of_Materials/09:_Bending_Loads), §9.1 (9.1), with section modulus S = I/c, gives the extreme-fiber stress magnitude as the bending moment divided by the section modulus. If the specified elastic limit is 150 MPa, the calculated bending stress is below it; that one check is not a complete design. In the materials lab, compare two concrete mixes at the same curing age: plot repeated cylinder strengths and report within-mix scatter before attributing a difference to water–cement ratio.

**Uncertainty lab.** A culvert flow is Q = A v with A = 0.50 ± 0.01 m² and v = 1.20 ± 0.06 m/s; the ± values are standard uncertainties and the two measurement errors are uncorrelated. Then Q = 0.60 m³/s. First-order propagation gives

$$
u_Q = \sqrt{(v\,u_A)^2 + (A\,u_v)^2} = \sqrt{0.012^2 + 0.030^2} = 0.032\ \text{m}^3/\text{s}.
$$

The velocity term contributes more variance. For the same fractional improvement in either instrument’s standard uncertainty, reducing the velocity uncertainty helps more.

**Semester 4: pipe and channel.** (a) Water at ρ = 1000 kg/m³ flows at Q = 0.10 m³/s through 500 m of 0.30 m diameter pipe with Darcy friction factor f = 0.02; neglect minor losses. Area 0.0707 m², velocity 1.41 m/s, pressure drop f (L/D) ρ V²/2 = 3.34 × 10⁴ Pa, a head loss of 3.40 m. (b) For steady uniform flow in a rectangular channel, take b = 3 m, depth 1 m, n = 0.015 s·m^(−1/3), S = 0.001. A = 3 m², R = 0.6 m, Q = (1/n) A R^(2/3) √S = 4.50 m³/s. Critical depth (q²/g)^(1/3) with q = 1.50 m²/s is 0.61 m < 1 m, so the flow is subcritical (Froude number 0.48).

**Semester 5: soil stress and foundation.** Sand has γ = 18 kN/m³ above a water table at 2 m and γsat = 20 kN/m³ below. At 5 m: total stress 18 × 2 + 20 × 3 = 96 kPa, pore pressure 9.81 × 3 = 29.4 kPa, effective stress 66.6 kPa. Rankine: for φ = 30°, Ka = 1/3; level, dry, cohesionless backfill with γ = 18 kN/m³ on a 4 m smooth wall gives 24 kPa at the base and a resultant 48 kN/m at H/3. Footing: B = 2 m, N = 300 kN/m, M = 40 kN·m/m. Eccentricity 0.133 m ≤ B/6 = 0.333 m, so the linear full-contact model predicts nonnegative pressure throughout; edge pressures 150 ± 60 = 90 and 210 kPa.

**Semester 6: risk and traffic.** A flood with annual exceedance probability 0.01 is exceeded at least once in 30 independent years with probability 1 − 0.99³⁰ = 0.26. Students explain why "100-year" does not mean "once per century". A triangular fundamental diagram with free speed 100 km/h, wave speed 20 km/h and jam density 150 veh/km has capacity 100 × 20 × 150/120 = 2500 veh/h per lane, at critical density 25 veh/km per lane (both input and output densities are per lane).

**Semester 7: constituent balance.** An ideally mixed, constant-volume tank with V = 500 m³, Q = 1000 m³/d and first-order decay k = 0.5 d⁻¹ receives 200 mg/L. At steady state

$$
c^* = \frac{Q\,c_{in}}{Q + kV} = \frac{1000 \times 200}{1000 + 250} = 160\ \text{mg/L}.
$$

A plug-flow reactor with the same residence time (0.5 d) gives 200 exp(−0.25) ≈ 156 mg/L. A 30 m × 5 m settler at Q = 0.10 m³/s has overflow rate 0.67 mm/s; a particle settling more slowly is captured only if its entry height lets it reach the floor before the outlet. A perfectly mixed room with equal supply and exhaust, no deposition or reaction, a ventilation rate of 0.05 m³/s, a constant 0.01 mg/s indoor source and 0.02 mg/m³ outdoors reaches 0.22 mg/m³. A solid-waste exercise applies the material-stock page: start with a nonnegative stock, add nonnegative inflow each period, and release no more than the available stock. The remaining stock never becomes negative.

**Semester 8: schedule and cost.** Activities (days): A 3; B 5 and C 2 after A; D 4 after B and C; E 6 after C; F 1 after D and E. Forward pass: earliest starts A 0, B 3, C 3, D 8, E 5, F 12, so the project takes 13 days. Backward pass: latest starts A 0, B 3, C 4, D 8, E 6, F 12. Float is zero on A–B–D–F, the critical path, and 1 day on C and E. Then an option costs 1,000 thousand monetary units now and saves 120 thousand at each year-end for 10 years, all in constant prices. At a 4% real discount rate the annuity factor is 8.111, so NPV ≈ 973 − 1000 = −27 thousand. All later flows are positive, so a negative NPV at 4% places the IRR below 4% (it is about 3.5%).

## Final semester capstone

Teams use [the worked pavement case](civil-environmental-highway-capstone.md) and [the runoff monitoring sequence](README.md). Read the original field table, reproduce two mass comparisons, normalize by area, and explain why a median event concentration cannot replace a volume-weighted measurement. Apply the stated hypothetical cost criterion to both inventories. Deliver a two-page memo that distinguishes measured facts from assumed values and names one additional measurement that could change the recommendation. The record contains no complete project cost, construction schedule or downstream damage estimate; the semester 8 worksheet teaches those tools without pretending they were measured here.

## Sustainability, decision and communication

Sustainability is assessed as accounting. Material stocks follow the [transfer-network stock balance](../../../../Economics/inventory-transport-and-spatial-models/stock-balances-on-transfer-networks/README.md). Money over time uses real present values. Water and pollutant loads use the semester 1 and 7 ledgers. Every memo answers three questions: what was measured, what was assumed, and what would change the decision.

Suggested weights: laboratories 25%, numerical problems 35%, memos 15%, capstone 25%. A correct number with wrong units, a missing boundary, or an assumption presented as a result loses the interpretation credit.

## Scope

Not covered: detailed code-based design, steel and concrete specifications, pavement thickness design and site-specific treatment process design. Those need standards and professional judgment that a reading guide cannot supply.
