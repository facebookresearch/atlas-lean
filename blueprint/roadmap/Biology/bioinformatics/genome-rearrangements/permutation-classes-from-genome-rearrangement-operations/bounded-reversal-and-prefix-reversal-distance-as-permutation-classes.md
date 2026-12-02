# Bounded reversal and prefix-reversal distance as permutation classes

**Setting.** A genome of $n$ ordered genes is modelled by a permutation $\pi\in S_n$. A *reversal* reverses a segment of consecutive entries of $\pi$; a *prefix reversal* reverses an initial segment. The reversal distance $rd(\pi)$ (resp. prefix-reversal distance $prd(\pi)$) is the minimum number of such operations sorting $\pi$ to the identity. Let $B_k^{(rd)}$ (resp. $B_k^{(prd)}$) be the set of permutations of any length with distance at most $k$.

A permutation $\sigma$ is a *pattern* of $\tau$ if some subsequence of $\tau$ is order-isomorphic to $\sigma$. A *peg permutation* $\pi^\varepsilon$ decorates each entry with $+$, $-$ or $\bullet$; its *grid class* $\mathrm{Grid}(\pi^\varepsilon)$ is the set of permutations obtained by replacing each $+$ entry with an increasing run of any length $\ge0$, each $-$ entry with a decreasing run of any length $\ge0$, and each $\bullet$ entry with either nothing or a single entry, then rescaling. A peg permutation is *clean compact* if it has no strip (maximal run of consecutive values $j,j+1,\dots$ decorated $+$/$\bullet$, or $j,j-1,\dots$ decorated $-$/$\bullet$) of length $\ge2$.

A reversal (resp. prefix reversal) acts on a peg permutation as an *oriented reversal*: it reverses the segment of the underlying permutation and swaps the decorations $+$ and $-$ of every entry in the segment, leaving $\bullet$ unchanged. The distance of a peg permutation is the least number of such operations turning it into the identity of the same length with no $-$ decoration (so $rd(1^-2^-)=2$ and $rd(2^+1^+)=3$), and the *decorated balls* $\hat B_k^{(rd)}$, $\hat B_k^{(prd)}$ are the sets of peg permutations of distance at most $k$. In the *peg pattern order*, $\sigma^{\varepsilon}=\sigma_1^{\varepsilon_1}\cdots\sigma_m^{\varepsilon_m}$ is a pattern of $\tau^{\eta}$ if some subsequence $\tau_{i_1}\cdots\tau_{i_m}$ is order-isomorphic to $\sigma$ and, for every $j$, $\varepsilon_j=+$ (resp. $-$) implies $\eta_{i_j}=+$ (resp. $-$); a $\bullet$ entry of $\sigma^\varepsilon$ may match any entry. The source prints the converse implication (a $+$ or $-$ entry of $\tau^\eta$ forces the same decoration in $\sigma^\varepsilon$), which contradicts its own example that $1^+2^\bullet3^+$ is a pattern of $1^+2^-3^+$; the form above is consistent with that example. The *clean compact peg basis* of a decorated ball is the set of clean compact peg permutations outside the ball that are minimal for this order among clean compact peg permutations.

**Theorem (pattern closure).** $B_k^{(rd)}$ is a down-set of the pattern order, i.e. a permutation class; so is $B_k^{(prd)}$.

**Theorem (generating permutations, reversals).** For every $k\ge1$ there are finitely many clean compact peg permutations $\alpha_{(1)},\dots,\alpha_{(N)}$, each of length $2k+1$, without $\bullet$ decorations and at reversal distance exactly $k$, such that

$$B_k^{(rd)}=\bigcup_{j=1}^{N}\mathrm{Grid}\big(\alpha_{(j)}\big),$$

and they are exactly the maximal clean compact peg permutations of distance at most $k$.

**Theorem (basis length, reversals).** For every $k\ge1$, every element of the clean compact peg basis of the decorated ball $\hat B_k^{(rd)}$ has length at most $2k+1$; in particular this basis is finite. For $k=1$ it is $\{1^-2^-,\ 2^+1^\bullet,\ 2^\bullet1^+\}$.

**Theorem (prefix reversals).** The generating set of $B_k^{(prd)}$ (its maximal clean compact peg permutations) has exactly $k!$ elements, and every clean compact peg basis permutation of $\hat B_k^{(prd)}$ has length at most $k+2$; length $k+2$ occurs only for the exceptional peg permutations of the source's Theorem 3.5, which with $n=k+2$ are

$$\Theta_e(n)=n^\bullet(n-2)^\bullet\cdots4^\bullet2^\bullet1^+3^\bullet\cdots(n-3)^\bullet(n-1)^\bullet,\qquad \Lambda_e(n)=(t+1)^+t^\bullet(t+2)^\bullet(t-1)^\bullet\cdots(n-1)^\bullet2^\bullet n^\bullet1^\bullet\quad(n\text{ even},\ t=n/2),$$

$$\Theta_o(n)=n^\bullet(n-2)^\bullet\cdots3^\bullet1^-2^\bullet4^\bullet\cdots(n-3)^\bullet(n-1)^\bullet,\qquad \Lambda_o(n)=t^-(t+1)^\bullet(t-1)^\bullet(t+2)^\bullet\cdots(n-1)^\bullet2^\bullet n^\bullet1^\bullet\quad(n\text{ odd},\ t=(n+1)/2);$$

these are clean compact peg basis permutations of $\hat B_k^{(prd)}$ of distance $n$ (for instance $\Theta_e(2)=2^\bullet1^+$, $\Lambda_e(2)=2^+1^\bullet$, $\Theta_o(3)=3^\bullet1^-2^\bullet$, $\Lambda_o(3)=2^-3^\bullet1^\bullet$).

## Expansion

If $\tau$ is sorted by $k$ reversals, deleting entries maps each reversal to a (possibly trivial) reversal of the pattern, giving pattern closure. Every sorting sequence for a peg permutation also sorts every monotone inflation, because a strip moves as a block; this is why the ball is a union of grid classes. A single reversal acting on $\mathrm{Grid}(\pi^\varepsilon)$ cuts at most two places, so the grid classes reached in one more step come from inserting two new strips, which raises the generator length by $2$ per step and gives length $2k+1$. For prefix reversals only one cut is made per step, giving the recursive construction that multiplies the number of generators by $k+1$ at step $k+1$, hence $k!$.

## Sources

- Giulio Cerbai, Luca Ferrari, "Permutation patterns in genome rearrangement problems: the reversal model", arXiv:1903.08774: Proposition 2.1 (down-set), Theorem 2.7 and Corollary 2.9 (generating permutations), Theorem 2.12, Corollary 2.13 and Proposition 2.14 (basis bounds), Proposition 3.1 and Theorems 3.2–3.3 (prefix generating set of size $k!$), Theorems 3.5, 3.8–3.9 (prefix basis bounds and exceptional permutations). <https://doi.org/10.48550/arXiv.1903.08774> Published version: Discrete Applied Mathematics 279 (2020) 34–48, <https://doi.org/10.1016/j.dam.2019.10.012>.
