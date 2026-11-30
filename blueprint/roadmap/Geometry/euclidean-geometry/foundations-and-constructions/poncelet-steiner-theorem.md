# Poncelet–Steiner theorem

Let $S$ be a finite set of at least two distinct points in the Euclidean plane. Every point in its straightedge-and-compass closure $C(S)$ is obtainable using an unmarked straightedge alone, provided that one circle of positive radius and its center are supplied in addition to $S$.

The supplied circle may be intersected by constructed lines, but no new circle is drawn. Straightedge-only constructions may use freely chosen auxiliary points and case distinctions; their precise model is part of the expansion below. This is not a claim about a bare straightedge, a circle with unknown center, or the ability to draw arbitrary circular arcs with a straightedge. A circle to be simulated is represented by its center and a point on it.

## Proof sketch

Construct parallels and bisected segments using the supplied centered circle, then simulate the intersections involving circles. The auxiliary-point rules and exceptional configurations must be handled in the construction model specified below.

## Depends on

- [Straightedge-and-compass point constructions](straightedge-and-compass-closure.md), for the constructions to be simulated.

## Proof depends on

None beyond the statement prerequisite; the construction model and intermediate lemmas are to be specified in the expansion below.

## Expansion

Specify a precise model of straightedge constructions with freely chosen points and case distinctions, following Akopyan and Fedorov, §§2 and 5, or the adversarial game of Uspenskiy and Shen, §§4–5. A fixed list of auxiliary-point operations with an informal “for every choice” clause is not a substitute for this model. State which geometric tests are permitted, how auxiliary points are requested, and what it means for every admissible play to produce the target after finitely many steps. Distinguish producing a configuration containing the target from recognizing the target within it.

Akopyan and Fedorov's general algorithm starts from four auxiliary points in general position and repeatedly adds all lines through pairs of points, intersections of distinct nonparallel lines, and isolated intersections with the supplied curves. Their Proposition 15 relates this to their dense-set definition of non-constructibility. Use this result, or the equivalent game treatment, to justify the chosen model rather than imposing an unsourced restriction to finitely many point and line exclusions.

The deterministic closure for compass constructions cannot simply be reused: beginning with only the center and one marked point of the supplied circle would keep every deterministically generated line on the same diameter. Break the classical parallel, midpoint and intersection constructions into lemmas with their exceptional configurations and case distinctions handled, then prove that each permitted straightedge-and-compass operation can be simulated.

## Sources

- Arseniy Akopyan and Roman Fedorov, [*Two circles and only a straightedge*](https://arxiv.org/abs/1709.02562v2), arXiv v2, December 25, 2017; published in *Proceedings of the American Mathematical Society* 147 (2019), 91–102. §1 states the theorem and attributes its proof to Steiner (1833); §2, Definition 4 and Remark 5, and §5, Proposition 15 and Remark 16, discuss auxiliary points, case tests and recognition.
- Vladimir Uspenskiy and Alexander Shen, [*Algorithms and Geometric Constructions*](https://arxiv.org/abs/1805.12579v1), arXiv v1, May 31, 2018, §§4–5, for the limitations of informal arbitrary-point conventions and the adversarial game model.
- Anton Petrunin, [*Euclidean plane and its relatives: a minimalist introduction*](https://arxiv.org/abs/1302.1630v25), arXiv v25, July 7, 2025, Chapter 19 §F, for the theorem as an equivalence of construction tools.
