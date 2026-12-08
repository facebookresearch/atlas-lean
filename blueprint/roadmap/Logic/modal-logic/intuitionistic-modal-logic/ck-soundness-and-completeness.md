# Soundness and strong completeness of CK

Let $\Gamma\subseteq\mathcal L$ be any set of formulas and let $\varphi\in\mathcal L$. Then $\Gamma\vdash_{\mathrm{CK}}\varphi$ if and only if every CK model validates $\Gamma\Rightarrow\varphi$: at each world of each model, if all formulas in $\Gamma$ are forced there, so is $\varphi$.

Derivability is local, using necessitation only on theorems. Semantically, the assumptions need hold only at the world under test, not throughout its model.

## Proof sketch

Soundness is by induction on the Hilbert derivation. For strong completeness the canonical worlds are segments $(T,U)$, with $T$ a prime CK theory and $U$ a set of prime theories. For every $\Box\psi\in T$ all members of $U$ contain $\psi$, and for every $\Diamond\psi\in T$ some member of $U$ contains $\psi$. The preorder compares the heads $T$ by inclusion; a segment can access every segment whose head belongs to its tail $U$. In particular, the all-formulas theory is allowed, and $(\mathcal L,\{\mathcal L\})$ is the exploding world. The segment truth lemma identifies forcing with membership in $T$. If $\Gamma$ does not derive $\varphi$, the Lindenbaum lemma yields a prime extension that still omits $\varphi$; a segment headed by it refutes the sequent.

## Depends on

- [Hilbert derivability in CK and its axiom extensions](ck-derivability.md)
- [CK birelational models and their local consequence](ck-birelational-model.md)

## Proof depends on

None.

## Sources

- J. de Groot, I. Shillito and R. Clouston, [*Semantical Analysis of Intuitionistic Modal Logics between CK and IK*](https://doi.org/10.1109/LICS65433.2025.00020), LICS 2025, Definition IV.1 and the local consequence definition, Proposition IV.3, and Theorem IV.9; the canonical proof uses Lemma III.3 and Definition IV.4 through Theorem IV.7. See [arXiv:2408.00262v3](https://arxiv.org/pdf/2408.00262v3), PDF pp. 4–5.
- M. Mendler and V. de Paiva, [*Constructive CK for Contexts*](https://ceur-ws.org/Vol-136/143.pdf), CRR 2005, §3, Definition 1 and Theorem 1 (PDF pp. 5–6), is the earlier result for a related semantics allowing fallible worlds and distinguishing local and global assumptions; it does not define the single-exploding-world frame class used here.
