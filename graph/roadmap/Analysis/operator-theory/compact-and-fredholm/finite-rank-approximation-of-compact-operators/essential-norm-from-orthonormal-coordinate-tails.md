# The essential norm from orthonormal coordinate tails

Let $T$ be a bounded operator on an infinite-dimensional separable complex Hilbert space $H$. Fix any orthonormal basis $(e_j)_{j\ge1}$, let $P_n$ project orthogonally onto the span of its first $n$ vectors, and put $Q_n=I-P_n$. The essential norm is the distance in operator norm to the compact operators on $H$:

$$
\|T\|_{\mathrm{ess}}=\inf_{K\text{ compact}}\|T-K\|.
$$

Each of the three sequences $\|TQ_n\|$, $\|Q_nT\|$ and $\|Q_nTQ_n\|$ decreases to $\|T\|_{\mathrm{ess}}$. Thus their common limit is independent of the chosen basis, and it is zero exactly when $T$ is compact. At a fixed cutoff the input-tail norm is already an exact approximation error:

$$
\min_{A\in\mathcal B(H),\ A=AP_n}\|T-A\|=\|TQ_n\|,
$$

attained by $A=TP_n$. The constraint means that $A$ uses only the first $n$ input coordinates; it does not allow all operators of rank at most $n$.

## Depends on

- [Compact Endomorphism Ideal](../../../not-yet-classified/calkin/compact-endomorphism-ideal.md): the distance is taken to compact bounded linear endomorphisms, not to the finite-dimensional projections themselves.
- [Closed subspaces as ranges of orthogonal projections](../../../hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md): $Q_n$ projects onto the orthogonal complement of the first $n$ basis vectors. Both projections are contractions, and $Q_{n+1}Q_n=Q_nQ_{n+1}=Q_{n+1}$.

## Proof depends on

- [An infinite-dimensional separable Hilbert space is isometrically isomorphic to $\ell^2$](../../../hilbert-spaces/separable-hilbert-spaces/separable-hilbert-iso-l2.md): for each fixed $v$, the squared norm $\|Q_nv\|^2$ is the tail sum of its squared basis coefficients, hence tends to zero.
- [Adjoint of a bounded operator between Hilbert spaces](../../bounded-operators/hilbert-adjoint-operator.md): if $F$ has finite rank, expand $Fx$ in a finite orthonormal basis $(u_j)$ of its range: $Fx=\sum_j u_j\langle F^*u_j,x\rangle$, using the inner product linear in the second argument. In $Q_nF$ the output vectors $Q_nu_j$ tend to zero; in $FQ_n$ the coefficient vectors $Q_nF^*u_j$ do so. Each term has norm bounded by the product of its two vector norms, so both finite sums tend to zero in operator norm.
- [Finite-rank approximation of compact operators](exists-finite-rank-approx.md): approximate a compact $K$ in norm by such $F$. Contractivity gives $\|Q_nK\|,\|KQ_n\|\to0$, hence also $\|Q_nKQ_n\|\to0$. For each of the three tails of $T$, subtract the corresponding tail of $K$: the remaining norm is at most $\|T-K\|$. This bounds each limit superior by the essential norm. Conversely each discarded operator, respectively $TP_n$, $P_nT$, or $P_nT+Q_nTP_n$, has finite rank. The definition of distance therefore bounds every tail norm below by the essential norm. The nesting of the $Q_n$ makes each norm nonincreasing. For the fixed-cutoff assertion, $(T-A)Q_n=TQ_n$ whenever $A=AP_n$, and $T-TP_n=TQ_n$. Finally compact operators are norm closed: a finite net for the image of the unit ball under an approximant becomes a net for the limiting image with its radius enlarged by the norm error.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=174), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §6.2, Lemma 6.9 and its proof of (iv) ⇒ (i), printed pp. 162–163: coordinate truncation and decay of the input tail for a compact operator. See also §5.2, (5.15)–(5.16) and the norm closure of the finite-rank operators before Lemma 5.6, printed p. 151. The three essential-norm limits and the fixed-cutoff minimum are deductions here from those approximation facts, not separate assertions of Lemma 6.9.
