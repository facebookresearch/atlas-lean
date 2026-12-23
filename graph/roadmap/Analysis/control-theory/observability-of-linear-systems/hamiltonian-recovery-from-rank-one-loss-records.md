# Hamiltonian recovery from rank-one loss records

Let $H$ be a bounded self-adjoint operator on a complex Hilbert space $\mathcal H$. The inner product is linear in its second slot, $ab^*$ denotes the operator $x\mapsto a\langle b,x\rangle$, and $e^{tG}=\sum_{n\ge0}t^nG^n/n!$ for a bounded operator $G$. In a single experiment the evolution has generator $G=-iH-P/2$, where $P=vv^*$ with $v\ne0$. For every *labeled* input $x$ one measures the remaining squared norm

$$q_t(x)=\|e^{tG}x\|^2,\qquad t\ge0.$$

This is not a return probability: no projection onto the input is made at readout. The first right derivative at zero determines $P$, including its strength $\|v\|^2$, though not the phase of $v$. For two models on the same space write $K$ for the second Hamiltonian and $D=K-H$. Their records through derivative order $N\ge2$ at zero agree on every input **if and only if** the losses agree and there is a real $c$ such that

$$D u=cu\quad\text{for every }u\in \operatorname{span}\{v,Hv,\ldots,H^{N-2}v\}.$$

This requires equality as vectors in $\mathcal H$, not just equality of compressed matrix elements. Consequently the complete record determines $H$ up to one additive scalar on $\mathcal C=\overline{\operatorname{span}}\{H^jv:j\ge0\}$ and an arbitrary bounded self-adjoint operator on $\mathcal C^\perp$, with no cross terms. Any time interval containing times arbitrarily close to zero gives the same full ambiguity. In dimension $d\ge2$, order $d+1$ suffices to determine the whole observable equivalence class; no smaller uniform order suffices, even for cyclic $v$.

**Linear reconstruction.** Polarize the measured derivatives to get the bounded self-adjoint operators $S_j$ such that $\langle x,S_jx\rangle=\partial_t^j q_t(x)|_{0}$. Set $P=-S_1$ and $S_0=I$. For data from a model the real affine linear equations in the self-adjoint unknown $X$ are

$$ i[X,S_j]=S_{j+1}+(P S_j+S_j P)/2,\qquad 1\le j<N.$$

Their complete solution set is exactly the set of Hamiltonians compatible to order $N$. Thus this is a reconstruction from measured operators, without first knowing a basis for $\mathcal C$. In finite dimension solve the displayed linear system in Hermitian matrix coordinates. For cyclic data and $N\ge d+1$, imposing $\operatorname{tr}X=0$ selects one representative. With all derivatives the same equations describe the full-record solutions in any dimension.

**Several separate loss experiments.** Use the same Hamiltonian with nonzero ports $P_a=v_a v_a^*$, one at a time, with labels retained. For finitely many ports, form a graph with one vertex per port and an edge when the cyclic subspaces $\mathcal C_a,\mathcal C_b$ are not orthogonal. The full records recover all the individual losses. There is precisely one free real scalar shift on the closed span of the cyclic subspaces in each connected component, plus an arbitrary bounded self-adjoint block on the orthogonal complement of all those spans. No other ambiguities occur. In particular mere spanning of the whole state space by the cyclic subspaces does not force a *single* unknown scalar.

## Depends on

- [Orthogonal projection onto the line of a unit vector](../../hilbert-spaces/hilbert-projection-theorem/orthogonal-projection-onto-a-unit-vector-line.md)
- [Representation of a C*-algebra on a Hilbert space; cyclic vector and cyclic representation](../../operator-algebras/representations-and-states/gns-construction/cstar-representation.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../operator-theory/bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)
- [Flow of a bounded linear operator](../../ordinary-differential-equations/one-parameter-groups-of-matrices/linear-flow.md)

## Proof depends on

- [Splitting the exponential series](../../ordinary-differential-equations/one-parameter-groups-of-matrices/exp-smul-eq-sum-add.md)

## Expansion

A good expansion links:

- A page defining the loss record $q_t(x)=\|e^{tG}x\|^2$ of a generator $G=-iH-P/2$ with rank-one loss $P=vv^*$.
- The power series of $q_t(x)$ in $t$ and the recursion $S_{n+1}=i[H,S_n]-(PS_n+S_nP)/2$ for its coefficient operators, with their rank-one form.
- The polarization identity for the quadratic form of a bounded operator (Teschl, Problem 0.22, (0.55), printed p. 25).
- The Krylov subspaces $\operatorname{span}\{v,Hv,\ldots,H^kv\}$: their chain stabilises by step $d-1$ in dimension $d$.
- A closed subspace invariant under a bounded self-adjoint operator reduces it.
- A real power series converging on $[0,\infty)$ whose zeros accumulate at $0$ vanishes identically.

## Related topics

- [Observability Gramian of a time-varying linear system](observability-gramian-time-varying.md): the observation Gramian for a known system describes visible initial states; here varying the labeled input is used instead to identify an unknown generator.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=77), §2.1, (2.11)–(2.12), printed p. 65, for the generator of a strongly continuous unitary group and the Schrödinger equation, the loss-free case of the evolution used here; Problem 0.22, (0.55), printed p. 25, for the polarization identity for the quadratic form of a sesquilinear form.

The main result is derived here.
