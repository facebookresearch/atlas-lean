# Impredicative invariants paradox

The invariant and token rules below entail a mask-1 update of falsity.

**Theorem.** Let the assertions form a frame and a unital commutative quantale on the same order, with separating product $\ast$ satisfying $P\ast Q\vdash P$ for all $P,Q$. Interpret existential quantification by joins. Assume a monotone persistence operator satisfying [the persistence laws](is-persistence-modality.md) and two monotone updates $U_0,U_1$, written $|\!\Rrightarrow_0,|\!\Rrightarrow_1$, each satisfying [the strong-update laws](is-strong-update.md), with $U_0P\vdash U_1P$ for every $P$. Assume a type $I$ and a connective $\boxed{\cdot}^{\cdot} : I \to \mathit{iProp} \to \mathit{iProp}$ with

- $P \vdash |\!\Rrightarrow_1 \exists \iota.\ \boxed{P}^{\iota}$ and $\boxed{P}^{\iota} \vdash \square \boxed{P}^{\iota}$;
- if $P \ast Q \vdash |\!\Rrightarrow_0 (P \ast R)$ then $\boxed{P}^{\iota} \ast Q \vdash |\!\Rrightarrow_1 R$.

Finally assume a type $G$ and $S, F : G \to \mathit{iProp}$ with $\mathrm{True} \vdash |\!\Rrightarrow_0 \exists \gamma.\ S(\gamma)$, $S(\gamma) \vdash |\!\Rrightarrow_0 F(\gamma)$, $S(\gamma) \ast F(\gamma) \vdash \mathrm{False}$ and $F(\gamma) \vdash F(\gamma) \ast F(\gamma)$. Then $\mathrm{True} \vdash |\!\Rrightarrow_1 \mathrm{False}$.

## Sources

- R. Jung, R. Krebbers, J.-H. Jourdan, A. Bizjak, L. Birkedal and D. Dreyer, "Iris from the ground up: a modular foundation for higher-order concurrent separation logic", *Journal of Functional Programming* 28, e20, 2018, open access <https://doi.org/10.1017/S0956796818000151> (version of record, Cambridge University Press), Section 8.2, Theorem 9 (with WEAKEN-MASK, INV-ALLOC, INV-PERSIST, INV-OPEN-NOLATER, START-ALLOC, START-FINISH, START-NOT-FINISHED, FINISHED-DUP).
- Iris Team, "The Iris 3.1 documentation", technical documentation (not peer reviewed) that the JFP article cites as its appendix (Iris Team, 2017), version of April 29, 2019, <https://plv.mpi-sws.org/iris/appendix-3.1.pdf>, Section 11.2, Theorem 4, Definition 24 and Lemmas 3-4 (proof), supplementary.
