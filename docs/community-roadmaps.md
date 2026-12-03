# Community roadmaps for higher and operator mathematics

The nine roadmaps below were proposed by Tsutomu Okano in
`Deicyde/mathgraph` and adapted to ATLAS by Vivien Cabannes. Together they
describe a connected graph of higher categories, homotopy theories,
K-theories, and operator mathematics. Their boundaries include the required
extensions and bridge packages appended to the original first deliveries.

| Roadmap | Mathematical boundary | Shared inputs |
| --- | --- | --- |
| [#4293](https://github.com/facebookresearch/atlas-lean/issues/4293) | Higher category theory, higher toposes, and extended field theories | Simplicial sets, enriched categories, model categories, and manifold theory |
| [#4294](https://github.com/facebookresearch/atlas-lean/issues/4294) | Unstable homotopy, homotopy operations, and calculus of functors | Classical spaces and CW pairs; the higher categorical language of #4293 |
| [#4295](https://github.com/facebookresearch/atlas-lean/issues/4295) | Stable homotopy, spectra, structured spectra, and bordism | Unstable homotopy and general higher categorical structure |
| [#4296](https://github.com/facebookresearch/atlas-lean/issues/4296) | Chromatic homotopy, elliptic cohomology, and topological modular forms | Stable homotopy, formal groups, elliptic curves, and spectral descent |
| [#4297](https://github.com/facebookresearch/atlas-lean/issues/4297) | Equivariant homotopy, genuine spectra, and equivariant K-theory | Stable homotopy, representation theory, and operator K-theory comparisons |
| [#4298](https://github.com/facebookresearch/atlas-lean/issues/4298) | Motivic homotopy and motivic comparisons | Higher descent, algebraic geometry, and algebraic K-theory |
| [#4299](https://github.com/facebookresearch/atlas-lean/issues/4299) | Algebraic K-theory, traces, and motivic connections | Stable categories, motivic homotopy, and operator comparison results |
| [#4300](https://github.com/facebookresearch/atlas-lean/issues/4300) | Noncommutative geometry, KK/E-theory, and noncommutative probability and information | Functional analysis, operator K-theory, and shared categorical foundations |
| [#4301](https://github.com/facebookresearch/atlas-lean/issues/4301) | Functional analysis, operator spaces and systems, and operator K-theory | Linear algebra, topology, integration, and channel representations |

The existing contributions include the model-category and higher-category
roadmap [#13764](https://github.com/facebookresearch/atlas-lean/pull/13764),
the algebraic-topology structure graph
[#13798](https://github.com/facebookresearch/atlas-lean/pull/13798),
the spectral-analysis graph
[#14027](https://github.com/facebookresearch/atlas-lean/pull/14027), and the
operator-algebra graph
[#14030](https://github.com/facebookresearch/atlas-lean/pull/14030).
Those contributions supply foundations and supporting articles; an overview
or an article marked for further expansion does not by itself cover every
individual construction and theorem in the roadmaps.

Each mathematical result has one canonical article. Comparisons between
presentations are separate results: a pointed simplicial adjunction is not
the classical based-space adjunction, and a native categorical model is not
its identification with the source's homotopy theory. Shared foundations
are linked from their existing homes rather than restated for each
application.

The coverage inventory checks precise statements, supporting definitions,
source editions, and statement and proof dependencies separately. New
planned statements follow the current
[graph rules](BLUEPRINT.md#graph-rules), including the requirement for
settling sources. A preprint requested by an older roadmap needs such a
source before its new statement enters the graph. Publication and
independent review remain part of each issue's completion contract.
