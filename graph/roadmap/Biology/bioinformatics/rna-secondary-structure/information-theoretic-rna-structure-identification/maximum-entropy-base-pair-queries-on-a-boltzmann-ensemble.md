# Maximum-entropy base-pair queries on a Boltzmann structure ensemble

**Setting.** Let $s$ be a finite sequence over an alphabet $B$, let $\mathrm{pair}$ be a complementarity relation on $B$, and let $m\in\mathbb N$ be the minimum hairpin size. Write $\Omega$ for the set of secondary structures of $s$: each structure $P$ is a set of disjoint, noncrossing pairs of positions $(i,j)$ with complementary bases and $i+m<j$. Take any probability mass function $p$ on $\Omega$. Its structural entropy is

$$
H(\Omega)=-\sum_{P\in\Omega}p(P)\log_2 p(P),
$$

in bits, with $0\log_2 0=0$ in all entropy formulas.

For any $i,j\in\mathbb N$, the query $X_{i,j}(P)$ returns $1$ if $(i,j)\in P$ and $0$ otherwise. Let $\Pr_p$ denote probability under $p$, write $p_{i,j}=\Pr_p(X_{i,j}=1)$, and let $\Omega_k^{i,j}$ be the block of structures for which the answer is $k\in\{0,1\}$. The entropy $H(\Omega_k^{i,j})$ uses the law renormalized on that block if its probability is positive; it is zero otherwise. Write $H(X_{i,j})$ for the entropy of the answer and $H(\Omega\mid X_{i,j})$ for the conditional entropy of the structure given the answer. The entropy reduction is $R(\Omega,X_{i,j})=H(\Omega)-H(\Omega\mid X_{i,j})$.

**Base-pair probabilities.** For any such law $p$ and every $i,j\in\mathbb N$,

$$
p_{i,j}=\sum_{P\in\Omega:\,(i,j)\in P}p(P).
$$

A weighted ensemble consists of a subset $A\subseteq\Omega$ and nonnegative real weights $u(P)$ on $A$. If $Z_A=\sum_{Q\in A}u(Q)>0$, its law assigns $u(P)/Z_A$ to $P\in A$ and zero outside $A$. Under this law $p_{i,j}$ equals the ensemble's base-pair probability, namely the total weight in $A$ of structures containing $(i,j)$ divided by $Z_A$. For McCaskill's product-weight ensemble, take $A=\Omega$ and nonnegative real pair weights $w_{a,b}$ for all $a,b\in\mathbb N$. Give $P$ weight $u(P)=\prod_{(a,b)\in P}w_{a,b}$, with the empty product equal to $1$. In this case $p_{i,j}$ equals McCaskill's [base-pair probability](../mccaskill-partition-function-for-rna-folding/pair-prob.md) $P(i,j)$.

**Boltzmann law.** For any loop energy model $L$, write $F_L(P)$ for the sum of the energies of the loops closed by pairs of $P$; the exterior loop contributes zero. The law of the Boltzmann ensemble at any real thermal-energy parameter $RT$ assigns to each $P\in\Omega$ the probability

$$
\frac{\exp(-F_L(P)/RT)}{\sum_{Q\in\Omega}\exp(-F_L(Q)/RT)}.
$$

At $RT=0$, the law is uniform, with the convention that a quotient $x/RT$ in an exponent is zero.

**Distinguished structure.** For $E\in[0,1]$, let $f(E)$ be the unique $q\in[1/2,1]$ satisfying

$$
-q\log_2 q-(1-q)\log_2(1-q)=E.
$$

The function satisfies

$$
f(1)=0.5,\qquad 0.8999<f(0.469)<0.9,\qquad 0.95<f(0.286)<0.9501.
$$

If $H(\Omega)\le 1$, there is a structure $P\in\Omega$ with $p(P)\ge f(H(\Omega))$.

**Conditional entropy and reduction.** For each $i,j\in\mathbb N$,

$$
H(\Omega\mid X_{i,j})=(1-p_{i,j})H(\Omega_0^{i,j})+p_{i,j}H(\Omega_1^{i,j}),
$$

and

$$
R(\Omega,X_{i,j})=H(X_{i,j})=-p_{i,j}\log_2 p_{i,j}-(1-p_{i,j})\log_2(1-p_{i,j}).
$$

**Optimal query.** Suppose $(i_0,j_0)$ maximizes $H(X_{i,j})$ over all $(i,j)\in\mathbb N^2$. Write $D_{i,j}=|\Pr_p(\Omega_0^{i,j})-\Pr_p(\Omega_1^{i,j})|$ for the imbalance between the two answer probabilities. For every $(i,j)\in\mathbb N^2$,

$$
D_{i_0,j_0}\le D_{i,j},\qquad R(\Omega,X_{i_0,j_0})\ge R(\Omega,X_{i,j}).
$$

The strict bounds on $f(0.469)$ and $f(0.286)$, and the statement for arbitrary probability laws and for every real $RT$, are derived here and proved in the linked Lean theorem.

## Remarks

The source's claims beyond the statement above.

- Iterating such queries builds an *ensemble tree* whose leaves have low entropy (arXiv:1909.05744, Section 4) (not read; unverified).

## Sources

- Thomas J. X. Li, Christian M. Reidys, "On an enhancement of RNA probing data using Information Theory", arXiv:1909.05744: Section 2 (bit queries); Section 4 (the ensemble tree, Propositions 1–3); Appendices F–G (proofs). <https://doi.org/10.48550/arXiv.1909.05744>
