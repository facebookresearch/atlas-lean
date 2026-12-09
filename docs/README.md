# Documentation

Notes on how ATLAS runs and how its tools work.
[CONTRIBUTING.md](../CONTRIBUTING.md), at the root of the repository, and the
[review guide](contributing/reviewing.md) hold the rules; these notes explain
them and go into detail.

## How the project runs

- [atlas-workflows.md](atlas-workflows.md): the diagrams of how work moves:
  one for the life of a pull request, from pick to merge, and one for running
  many agents.
- [contributing/](contributing/): one guide per step of the
  [typical workflow](../CONTRIBUTING.md#a-typical-workflow):
  [picking work](contributing/picking-work.md),
  [working on a pull request](contributing/working.md) with its
  [Lean and graph details](contributing/graph-in-pull-requests.md),
  [public references](contributing/public-references.md) and
  [code style](contributing/code-style.md), and the
  [review guide](contributing/reviewing.md): what a review checks.
- [infra/](infra/): how the project's infrastructure runs:
  [checks](infra/checks.md), [merging](infra/merging.md) and the
  [CI guide](infra/ci.md).
- [scaling.md](scaling.md): what has limited how fast ATLAS grows, and what
  helps.
- [glossary.md](glossary.md): the words used in this repository, in plain
  terms.
- [version-bumps.md](version-bumps.md): moving to new releases of Lean, Mathlib, CSLib and
  Physlib.

## The graph and the website

- [BLUEPRINT.md](BLUEPRINT.md): building and maintaining the dependency
  explorer, and the rules for the graph.
- [cards.md](cards.md): cards, the wiki's reading level.
- [mathgraph-import.md](mathgraph-import.md): the retired mathgraph importer,
  and the map of the pages it imported.
- [mathlib-layer.md](mathlib-layer.md): the Mathlib layer of the dependency
  graph.
- [mathlib-pages.md](mathlib-pages.md): the website's pages for Mathlib.

## Library notes

- [complexity-framework.md](complexity-framework.md): the canonical complexity
  framework.
- [functional-analysis-cstar-foundations.md](functional-analysis-cstar-foundations.md):
  C-star algebra and operator foundations.
- [logics.md](logics.md): program logics and verification conditions.
- [specifications.md](specifications.md): relational specifications.

## Records and guides

- Biomedical discovery infrastructure: [undergraduate: trace a count](teaching/biomedical-discovery-infrastructure/undergraduate.md) and [graduate: prove what a release preserves](teaching/biomedical-discovery-infrastructure/graduate.md), with a [reuse and gap ledger](teaching/biomedical-discovery-infrastructure/ledger.md). Both courses use the same invented releases.

- [Algorithmic mechanism design](teaching/algorithmic-mechanism-design/README.md): a fourteen-week graduate course on truthful allocation, approximation and pricing, with Lean exercises and a two-part auction capstone.
- [Graduate contract theory](teaching/contract-theory.md): design outcome-based wages, solve the two-type screening problem, and compute an optimal commission for additive actions. Includes a [worked Lean capstone](teaching/examples/ContractTheoryCapstone.lean) and a [dated research seminar](teaching/contract-theory-frontier.md).

- [EconCS foundations: players, preferences, profiles, and utility](teaching/econcs-foundations.md): a semester on what utility numbers preserve, from finite menus to random allocations.
- [Sequential-move and repeated games](teaching/sequential-and-repeated-games.md): a fourteen-week course on which threats and promises survive, from backward induction and Kuhn's equivalence to grim trigger and the Nash-reversion folk theorem, with an [exercise dossier](teaching/sequential-and-repeated-games-exercises.md) and [worked solutions](teaching/sequential-and-repeated-games-solutions.md).
- [Automated mechanism design](teaching/automated-mechanism-design.md): a fourteen-week course on compiling incentive constraints, certifying optimal mechanisms and testing where the results stop applying.
- [Simple versus optimal mechanisms](teaching/simple-versus-optimal-mechanisms/README.md): a graduate semester on the revenue lost to simpler single-item auctions, with worked bounds, counterexamples, and a two-bidder uniform capstone.
- [Social choice and rank aggregation](teaching/social-choice-rank-aggregation.md): compare the axioms and computational cost of voting rules, from two alternatives to a certified three-way majority cycle.
- [Fair division](teaching/fair-division/README.md): a fourteen-week course on indivisible goods, cake and rent, with worked examples and a runnable Lean capstone.

- [Exchange Markets and Market Equilibrium](teaching/exchange-markets/README.md): a fourteen-week course with checked exchange and Fisher theorems, boundary exercises and a two-consumer capstone.
- [Matching markets](teaching/matching-markets.md): a semester on blocking pairs, deferred acceptance, housing trades and contracts, with a reproducible capstone.
- [Natural language processing](teaching/natural-language-processing.md): an upper-division course on predicting words, decoding tags, parsing spans and scoring held-out text.
- [Computation of equilibria in repeated-move games](teaching/repeated-move-games.md): follow empirical best responses from Robinson to Shapley, then audit the deviations ruled out by each form of regret.
- [Digital computer design](teaching/digital-computer-design.md): two undergraduate courses connecting truth tables and finite-width arithmetic to a worked clocked accumulator.

- [Genes and Environment](teaching/genes-and-environment.md): an undergraduate course on four observed risks and a graduate course on how their contrasts change with the target population and exposure recording.
- [Undergraduate biological engineering](teaching/biological-engineering-undergraduate.md): eight semesters from molecular balances to a bead-image measurement and a passive tracer design project.
- [Taxonomy of disease](teaching/disease-taxonomy.md): undergraduate episode counts, graduate crosswalks and held-out subtype comparisons, with a reuse and gap ledger.
- [Upper-division seismology and inverse geophysics](teaching/seismology-and-inverse-geophysics.md): follow an elastic wave to an arrival pick and test what two travel times can resolve.
- [provenance/](provenance/): where moved or reused code came from.
- [teaching/](teaching/): teaching examples, and reading guides that map
  courses, books and papers to the graph.
- [Civilian naval architecture and marine engineering](../blueprint/roadmap/Physics/fluid-mechanics/buoyancy-and-flotation-of-a-prism/toy-vessel-loading/README.md): draw a toy hull, read its hydrostatic curve and compare two loading records.
- [Mechanical engineering](teaching/mechanical-engineering-undergraduate.md): an eight-semester undergraduate route from load paths and energy balances to a worked cylindrical-insulation design.
- Biomedical prediction across sites: [undergraduate audit](teaching/biomedical-prediction/undergraduate.md) and [graduate transfer and validation](teaching/biomedical-prediction/graduate.md) share an invented two-institution table. See the [reuse and gap ledger](teaching/biomedical-prediction/README.md).
- [Statistical pattern recognition](teaching/statistical-pattern-recognition.md): fit two classifiers for artificial tiles, choose a bin under unequal costs, and evaluate both rules on held-out labels.
- [Multi-parameter revenue-optimal auctions](teaching/multi-parameter-revenue-optimal-auctions.md): fourteen graduate lessons from joint lotteries to a certified two-item auction.
- [Automated reasoning](teaching/automated-reasoning.md): undergraduate and graduate courses on proof search, type checking, constraint solving and optimization, with certificate-based labs.
- [Extreme-value distributions](../blueprint/roadmap/Probability/distributions/distribution-functions/extreme-value-distributions/README.md): three undergraduate lessons from an exact sample maximum to a Gumbel limit and threshold exceedances.
- Stochastic processes and applications: [undergraduate modeling](teaching/stochastic-processes-undergraduate.md) covers random walks, branching, renewals and queues; [graduate theory and applications](teaching/stochastic-processes-graduate.md) covers path-space limits, martingales, stochastic integration and diffusions.
- [Auctions and mechanism design](teaching/auctions-and-mechanism-design/README.md): a graduate semester from truthful payments and Myerson's lemma to optimal, competitive and multidimensional auctions, with worked solutions and exercises linked to Lean checks.
- [Graduate combinatorial auctions](teaching/combinatorial-auctions-graduate.md): bundle demand, optimal allocations, item prices and VCG payments, with a [worked problem set](teaching/combinatorial-auctions-graduate-exercises.md).
- [Bayesian data analysis](teaching/bayesian-data-analysis.md): an upper-division course on predicting two trials, checking their observation model, and sharing information across groups.
- Clinical decision making: [undergraduate decisions from a two-way table](../blueprint/roadmap/Probability/bayesian-statistics/decision-theory/clinical-decision-making/undergraduate.md), [graduate policies and information value](../blueprint/roadmap/Probability/bayesian-statistics/decision-theory/clinical-decision-making/graduate.md), and the [formalization guide](teaching/clinical-decision-making.md).
- [Mathematical methods for economics and computation](teaching/econcs-methods/README.md): fifteen weeks from greedy choice and linear-programming certificates to assignment, rounding and the existence of equilibria, with exact checks and a dated research frontier.
- [Algorithms for EconCS](teaching/algorithms-for-econcs/README.md): fifteen weeks on approximation, randomization and complexity for allocation and packing problems, keeping guarantees apart from cost bounds, with a Lean client of the reused results.
