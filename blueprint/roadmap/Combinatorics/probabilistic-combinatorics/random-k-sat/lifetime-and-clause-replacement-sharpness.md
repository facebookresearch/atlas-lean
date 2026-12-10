# Sharpness of k-SAT lifetime and clause-replacement estimates

Fix an integer $k\ge3$. On $u\ge k$ Boolean variables, a uniform proper clause of width $s\in\{k-1,k\}$ chooses a uniform $s$-element support and independent fair signs on that support. An assignment satisfies the clause if it agrees with at least one sign. Draw clauses independently, with replacement. For a set $S$ of assignments let $B_s(S,g)$ be the probability that no **single** assignment in $S$ satisfies all of the first $g$ clauses. Write $L_s(S)$ for the totalized real sum of the iterated survival values, including time zero. Then:

* For every $\gamma<k/(k-1)$ and $D,A>0$, and every natural $N$, there are $u\ge\max(N,k)$ and nonempty $S$ with $B_{k-1}(S,1)\ge A u^{-(k-1)}$ and $D B_{k-1}(S,1)^{-\gamma}< L_k(S)$.
* There are dimensions $u_g$ and sets $S_g$, nonempty with $u_g\ge k$ for $g\ge2$, such that $B_{k-1}(S_g,1)-B_k(S_g,g)$ is asymptotically equivalent to $2^{-k}g^{-(k-1)}$ as $g\to\infty$.
* There is no real sequence $e_g=o(g^{-(k-1)})$ for which $B_{k-1}(S,1)-e_g\le B_k(S,g)$ for all $u\ge k$, nonempty $S$, and integers $g\ge2$.

## From the clause average to prefix survival

For $s\in\{k-1,k\}$ there are $M_s=2^s\binom{u}{s}>0$ equally likely clauses. Let $S_c$ be the subset of $S$ satisfying $c$, and let $p_m(S)$ be the probability of prefix survival. Then $p_0(S)=\mathbf{1}_{S\ne\varnothing}$. Conditional on the first clause being $c$, a witness for the next $m$ clauses must belong to $S_c$, and the remaining clauses still have their original product law. Thus

$$
p_{m+1}(S)=\frac1{M_s}\sum_c p_m(S_c).
$$

The right side is exactly the finite `clauseStep` applied to $p_m$. Induction on $m$, for all $S$ including the empty set, identifies `survivalValue` with $p_m(S)=1-B_s(S,m)$.

For a fixed assignment exactly one of the $2^s$ sign patterns on each support falsifies the clause. Independence gives that assignment survival probability $(1-2^{-s})^m$. Taking the union over the finite set $S$ gives

$$
0\le p_m(S)\le |S|(1-2^{-s})^m.
$$

The geometric majorant is summable. Hence the totalized real sum $L_s(S)$ is the ordinary convergent sum $\sum_{m\ge0}p_m(S)$ and majorizes every finite partial sum.

## Counting on a subcube

Prescribe the values of $b$ of the $u$ coordinates, and let $S$ contain all extensions. One clause kills $S$ exactly when its support is entirely prescribed and each sign disagrees with its prescribed value. Indeed, a matching prescribed sign satisfies it throughout $S$; a free coordinate can instead be set to match its sign. Therefore

$$
a_s:=B_s(S,1)=2^{-s}\frac{\binom b s}{\binom u s},
$$

with zero numerator for $b<s$. For fixed $s$ as $b,u\to\infty$, the fraction is $(b/u)^s(1+o(1))$: divide each factor $(b-i)/(u-i)$, $0\le i<s$, by $b/u$.

A block of $g$ width-$k$ clauses contains an individually lethal clause with probability $q_g=1-(1-a_k)^g$. Suppose there is none and no two supports share a free coordinate. Ignore the clauses already satisfied by a prescribed sign. Each remaining clause has a free coordinate, since otherwise it would be lethal. Choose one such coordinate per remaining clause and set it to match its sign. These choices do not conflict; extending arbitrarily on the other free coordinates gives **one** assignment satisfying the entire block.

For two independent supports the expected number of common free coordinates is $(u-b)(k/u)^2\le k^2/u$, since each coordinate has inclusion probability $k/u$ in each support, independently across the two supports. This bounds the probability of any free overlap for the pair. A union bound over pairs yields

$$
q_g\ \le\ B_k(S,g)\ \le\ q_g+\binom g2\frac{k^2}{u}. \tag{1}
$$

For example, with $u=k=3$ and $S=\{000,001\}$, exactly one of the twelve width-two clauses kills $S$. No width-three clause does. Each width-three clause falsifies exactly one assignment, so precisely two of the $8^2$ ordered pairs kill $S$: the clauses falsifying $000$ and $001$, in either order.

## Lifetime: a persistent prefix

Take integers $t\ge2$, and use $u=t^{4k}$, $b=t^{4k-1}$ and $m=t^k$. Then $a_{k-1}\sim 2^{1-k}t^{-(k-1)}$, so $a_{k-1}u^{k-1}\to\infty$. Moreover $a_k\le 2^{-k}t^{-k}$ because each factor $(b-i)/(u-i)$ is at most $b/u$. From (1) and $q_m\le m a_k$,

$$
B_k(S,m)\le 2^{-k}+\tfrac12 k^2 t^{-2k}<\tfrac12
$$

for all sufficiently large $t$. Survival is decreasing in the prefix length. The first $m+1$ terms in the convergent lifetime sum therefore give $L_k(S)\ge(m+1)/2$. For every fixed real $\gamma<k/(k-1)$ and $D>0$,

$$
\frac{D a_{k-1}^{-\gamma}}{t^k}
\sim D\,2^{(k-1)\gamma}t^{(k-1)\gamma-k}\longrightarrow0.
$$

This also holds for $\gamma\le0$, since $a_{k-1}$ is positive for large $t$. Given $A>0$ and $N$, choose $t$ large enough that $u\ge\max(N,k)$, $a_{k-1}u^{k-1}\ge A$, and $D a_{k-1}^{-\gamma}<t^k/2\le L_k(S)$. The subcube is nonempty.

## Replacement: the signed discrepancy

Use a separate family. For each integer $g\ge2$ put $u_g=g^{2k+2}$, $b_g=g^{2k+1}$, and let $S_g$ fix the first $b_g$ bits to zero. These dimensions are at least $k$ and every $S_g$ contains the zero assignment. At $g=0,1$ one may take $u_g=k$ and $S_g$ to be the full cube. Since $b_g/u_g=1/g$, the subcube count gives $a_{k-1}\sim 2^{1-k}g^{1-k}$ and $a_k\sim 2^{-k}g^{-k}$.

The first two inclusion-exclusion bounds for the independent single-clause kills give $0\le g a_k-q_g\le\binom g2 a_k^2=O(g^{2-2k})$. The collision error in (1) is $O(g^{-2k})$. Both are $o(g^{1-k})$. Hence $B_k(S_g,g)=2^{-k}g^{1-k}+o(g^{1-k})$, and subtraction gives

$$
B_{k-1}(S_g,1)-B_k(S_g,g)=(2^{1-k}-2^{-k})g^{1-k}+o(g^{1-k})
\sim 2^{-k}g^{1-k}.
$$

A uniform lower comparison would force $e_g$ to be **at least** this difference on the displayed family. Thus $\liminf_{g\to\infty} e_g/g^{1-k}\ge 2^{-k}>0$, contradicting little-$o$, without assuming a sign for $e_g$.

## Depends on

- [Proper clauses, signed supports and the counting law](proper-clause-probability.md)
- [Proper-clause streams, survival and first failure](proper-clause-stream-and-survival.md)
- [Block-kill mass formula](block-kill-probability-eq-mass.md)
- [Survival sum formula for lifetime](lifetime-eq-tsum.md)

## Proof depends on

- [Satisfaction in the signed-support representation](clause-sat-iff-exists-sign.md)
- [Uniform clause mass](clause-law-apply.md)
- [Product representation of the stream law](stream-law-eq-infinite-pi.md)
- [Common assignment for prefix survival](prefix-survives-iff.md)
- [Survival value at zero](survival-value-zero.md)
- [Finite mean for a clause step](clause-step-eq-sum.md)
- [One more survival step](survival-value-succ.md)

## Expansion

Separate the survival recursion and summability argument from the subcube count and the free-coordinate overlap bound. The count and overlap bound feed two different constructions: a lower bound for the lifetime, and an equivalent for the replacement discrepancy. The uniform-error obstruction uses the sign of the latter. Neither construction gives a matching variance asymptotic at $k=3$.

## Sources

- ATLAS, [signed supports and clause satisfaction](https://github.com/facebookresearch/atlas-lean/blob/0cddb8681657c90f2a99196f3684ae90b6bc6a1f/CSLibExt/Combinatorics/RandomKSat.lean#L54-L115) and [the product law, prefix event, clause average and lifetime](https://github.com/facebookresearch/atlas-lean/blob/0cddb8681657c90f2a99196f3684ae90b6bc6a1f/CSLibExt/Combinatorics/RandomKSatStream.lean#L75-L159).
- [Pinned source statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SATSharpness.lean#L58-L73)
- [Scope of the source formalization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/235.md)
- [Accompanying manuscript: Variance of the Random $k$-SAT Hitting Time](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Variance-of-the-Random-k-SAT-Hitting-Time-September-27-2026/article.pdf)
- [Background: Friedgut, *Sharp thresholds of graph properties, and the k-sat problem*, Journal of the American Mathematical Society 12 (1999), 1017–1054](https://doi.org/10.1090/S0894-0347-99-00305-7)
