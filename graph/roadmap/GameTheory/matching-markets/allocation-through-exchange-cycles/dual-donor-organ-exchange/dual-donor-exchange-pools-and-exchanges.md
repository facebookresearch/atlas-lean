# Dual-donor exchange pools and exchanges

Let `$\mathcal B = \{O, A, B, AB\}$` be the set of blood types, and let `$\trianglerighteq$` be the partial order of blood-type compatibility: `$X \trianglerighteq Y$` (a donor of type `$X$` can donate to a patient of type `$Y$`) exactly when `$X = Y$`, or `$X = O$`, or `$Y = AB$`. Each patient comes with two donors, forming a _triple_ of type `$X - Y - Z \in \mathcal B^3$`, where `$X$` is the patient's blood type and `$Y$`, `$Z$` are her donors' types. The order of the donors does not matter. A triple is _compatible_ if `$Y \trianglerighteq X$` and `$Z \trianglerighteq X$`; the patient can then receive both organs from her own donors.

An _exchange pool_ is a vector of nonnegative integers `$E = \{n(X - Y - Z) : X - Y - Z \in \mathcal B^3\}$` with `$n(X - Y - Z) = n(X - Z - Y)$` for all types and `$n(X - Y - Z) = 0$` for every compatible type; `$n(X - Y - Z)$` is the number of participating triples of that type.

For `$K \ge 2$`, a _`$K$`__-way exchange_ consists of `$K$` triples of the pool and an assignment of their `$2K$` donors to their `$K$` patients. Each donor gives to one patient and each patient receives from two donors, and every patient's two donors are blood-type compatible with her. Since every triple in a pool is incompatible, each patient in an exchange receives at least one organ from a donor of another triple.

## Expansion

Statement prerequisites:

None: the model uses only finite sets and a partial order on four blood types.

Proof prerequisites:

None: a definition has no proof. The source describes exchanges informally, as triples swapping one or both donors so that each patient receives two compatible organs; this page states the notion its proofs use. The order on blood types is the one drawn in the source's Figure 3.

## Sources

- Haluk Ergin, Tayfun Sönmez and M. Utku Ünver, "Dual-donor organ exchange", Econometrica 85 (2017), 1645–1671, Section 4, Definition 1 and Figure 3, and the description of exchanges in Sections 3–5; read in the copy of the published article posted on the third author's publications page. <https://doi.org/10.3982/ECTA13971>
