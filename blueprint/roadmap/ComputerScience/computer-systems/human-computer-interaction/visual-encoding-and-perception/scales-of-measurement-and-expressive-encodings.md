# Scales of measurement, invariance and expressive visual encodings

Measurement theory classifies scales by the transformations that leave scale form invariant; Mackinlay's expressiveness criterion applies an analogous semantic precision requirement to graphical encodings.

**Scale types (definition).** A scale assigns real numbers to objects. Following Stevens (1946, Table 1), its type is characterized by its group of admissible transformations $f : \mathbb{R} \to \mathbb{R}$ leaving the scale form invariant, with each group contained in the one above it:

1. *nominal*: the permutation group, every bijection (one-to-one substitution) $f$;
2. *ordinal*: the isotonic group, every strictly increasing function $f$;
3. *interval*: the positive affine (order-preserving linear) group $f(x) = ax + b$ with $a > 0$;
4. *ratio*: the positive similarity group $f(x) = ax$ with $a > 0$.

Stevens writes the last two formulas in Table 1 as $x' = ax + b$ and $x' = ax$; requiring $a > 0$ enforces Stevens's inclusion condition that each transformation group is a subgroup of the group above it (preserving order).

**Scale-invariant (permissible) statement (definition).** A statement or statistic about scale values is permissible (invariant) for a scale type if its truth value (or designated value/location) is unchanged whenever every scale value $x$ is replaced by $f(x)$, for every admissible transformation $f$ of that scale type. For example, Stevens notes that Centigrade and Fahrenheit temperatures are related by $x' = ax + b$ (interval scales), so asserting that one temperature is twice another is not invariant.

**Expressiveness (definition).** In Mackinlay's formalization of graphical languages (1986, Section 5), a set of facts is *expressible* in a graphical language if the language contains a graphical sentence that:

1. encodes all the facts in the set, and
2. encodes only the facts in the set.

Mackinlay illustrates condition 1 by proving (Theorem 1) that a one-to-many relation cannot be expressed by a single horizontal-position axis when each mark uniquely represents a first-domain value, and illustrates condition 2 with a bar chart of a nominal attribute (Figure 11, the Nation relation), where bar lengths encode an unintended ordering on unordered categories.

**Boundary.** Scale types, invariance, and expressiveness are definitions. *Effectiveness*—which expressive encoding a viewer reads most accurately—depends on human perception; Mackinlay (Section 6) explicitly notes that no empirically verified general theory of effectiveness exists and presents a conjectural ranking extending Cleveland and McGill's quantitative task ranking (Figures 14–15).

## Depends on

None.

## Proof depends on

None.

## Expansion

The following elementary invariance checks are derived directly from the definitions above.

1. Comparing sample means ($\bar{X} < \bar{Y}$) of nonempty finite samples is invariant for interval scales because $a\bar{X} + b < a\bar{Y} + b$ iff $\bar{X} < \bar{Y}$ for $a > 0$; it fails for ordinal scales, as $X = \{1, 4\}$ and $Y = \{2, 2\}$ satisfy $\bar{X} = 2.5 > 2 = \bar{Y}$, while a strictly increasing map with $f(1) = 1$, $f(2) = 3$, $f(4) = 4$ gives $\overline{f(X)} = 2.5 < 3 = \overline{f(Y)}$.
2. For finite samples of odd size, comparing sample medians is invariant for ordinal scales because any strictly increasing map sends the middle order statistic to the middle order statistic.
3. The ratio relation $x = 2y$ is invariant for ratio scales ($ax = 2ay$ for $a > 0$) but fails for interval scales: $20^\circ\mathrm{C} = 2 \cdot 10^\circ\mathrm{C}$, while in Fahrenheit $68^\circ\mathrm{F} \ne 2 \cdot 50^\circ\mathrm{F}$.

## Sources

- S. S. Stevens, "On the theory of scales of measurement", *Science* 103(2684):677–680, 1946, [doi:10.1126/science.103.2684.677](https://doi.org/10.1126/science.103.2684.677): Table 1 (p. 678), the four scales, basic empirical operations, mathematical transformation groups, subgroup nesting, and permissible (invariantive) statistics; p. 679, Centigrade/Fahrenheit interval-scale example.
- J. Mackinlay, "Automating the design of graphical presentations of relational information", *ACM Transactions on Graphics* 5(2):110–141, 1986, [doi:10.1145/22949.22950](https://doi.org/10.1145/22949.22950) (checked in the SIGGRAPH '87 republication in the Xerox PARC archive): Section 5 (Expressiveness), the two expressiveness conditions, Theorem 1, and Figure 11 (bar chart of the nominal Nation relation); Section 6 (Effectiveness), statement that no empirically verified theory of effectiveness exists, and Figures 14–15 (conjectural perceptual task ranking).
