# Scales of measurement, invariance and expressive visual encodings

Measurement theory classifies scales by the transformations that leave scale form invariant; Mackinlay's expressiveness criterion applies an analogous semantic precision requirement to graphical encodings.

**Scale types (definition).** A scale assigns real numbers to objects. The object type is arbitrary, with no finiteness or nonemptiness assumption. Following Stevens (1946, Table 1), its type is characterized by its group of admissible transformations `$f : \mathbb{R} \to \mathbb{R}$` leaving the scale form invariant, with each group contained in the one above it. Transformations are represented as real permutations, and admissible classes as subgroups under composition. The ordinal class therefore consists of strictly increasing bijections: a strictly increasing real function need not be surjective.

1. _nominal_: the permutation group, every bijection (one-to-one substitution) `$f$`;
2. _ordinal_: the isotonic group, every strictly increasing bijection `$f$`;
3. _interval_: the positive affine (order-preserving linear) group `$f(x) = ax + b$` with `$a > 0$`;
4. _ratio_: the positive similarity group `$f(x) = ax$` with `$a > 0$`.

Stevens writes the last two formulas in Table 1 as `$x' = ax + b$` and `$x' = ax$`; requiring `$a > 0$` enforces Stevens's inclusion condition that each transformation group is a subgroup of the group above it (preserving order).

**Scale-invariant (permissible) statement (definition).** A statement or statistic about scale values is permissible (invariant) for a scale type if its truth value or designated statistic output is unchanged whenever every scale value `$x$` is replaced by `$f(x)$`, for every admissible transformation `$f$` of that scale type. The condition quantifies over every assignment `$s : \mathrm{Object} \to \mathbb{R}$`, using the same `$f$` for every object. For a statement `$P : (\mathrm{Object} \to \mathbb{R}) \to \mathrm{Prop}$`, truth preservation means `$P(f \circ s) \leftrightarrow P(s)$`. For a statistic `$T : (\mathrm{Object} \to \mathbb{R}) \to \mathrm{Value}$`, with arbitrary output type `Value`, invariance means `$T(f \circ s) = T(s)$`. A real-valued designated location is instead equivariant when `$T(f \circ s) = f(T(s))$` for every assignment and admissible transformation; equivariance and invariance are separate conventions. For example, Stevens notes that Centigrade and Fahrenheit temperatures are related by `$x' = ax + b$` (interval scales), so asserting that one temperature is twice another is not invariant.

**Expressiveness (definition).** In Mackinlay's formalization of graphical languages (1986, Section 5), a set of facts is _expressible_ in a graphical language if the language contains a graphical sentence that:

1. encodes all the facts in the set, and
2. encodes only the facts in the set.

Here the sentence and fact types are arbitrary, with no finiteness or nonemptiness assumptions. A language is a set of sentences, and a semantics assigns a set of encoded facts to each sentence. Expressibility is equivalent to the existence of one sentence in the language whose encoded facts contain the target set and are contained in it. This is an abstract semantic definition and specifies no visualization renderer.

Mackinlay illustrates condition 1 by proving (Theorem 1) that a one-to-many relation cannot be expressed by a single horizontal-position axis when each mark uniquely represents a first-domain value, and illustrates condition 2 with a bar chart of a nominal attribute (Figure 11, the Nation relation), where bar lengths encode an unintended ordering on unordered categories.

**Boundary.** Scale types, invariance, and expressiveness are definitions. _Effectiveness_—which expressive encoding a viewer reads most accurately—depends on human perception; Mackinlay (Section 6) explicitly notes that no empirically verified general theory of effectiveness exists and presents a conjectural ranking extending Cleveland and McGill's quantitative task ranking (Figures 14–15).

## Expansion

Related invariance characterizations on the roadmap include [Admissible ratio-scale recodings](../../../../Probability/statistical-estimation/item-response-models/scales-of-measurement/ratio-scale-admissible-iff.md) and [Affine recodings preserving ratios of values](../../../../Probability/statistical-estimation/item-response-models/scales-of-measurement/forall-affine-div-affine-eq-div-iff.md).

## Sources

- S. S. Stevens, "On the theory of scales of measurement", *Science* 103(2684):677–680, 1946, [doi:10.1126/science.103.2684.677](https://doi.org/10.1126/science.103.2684.677): Table 1 (p. 678), the four scales, basic empirical operations, mathematical transformation groups, subgroup nesting, and permissible (invariantive) statistics; p. 679, Centigrade/Fahrenheit interval-scale example.
- J. Mackinlay, "Automating the design of graphical presentations of relational information", *ACM Transactions on Graphics* 5(2):110–141, 1986, [doi:10.1145/22949.22950](https://doi.org/10.1145/22949.22950) (checked in the SIGGRAPH '87 republication in the Xerox PARC archive): Section 5 (Expressiveness), the two expressiveness conditions, Theorem 1, and Figure 11 (bar chart of the nominal Nation relation); Section 6 (Effectiveness), statement that no empirically verified theory of effectiveness exists, and Figures 14–15 (conjectural perceptual task ranking).
