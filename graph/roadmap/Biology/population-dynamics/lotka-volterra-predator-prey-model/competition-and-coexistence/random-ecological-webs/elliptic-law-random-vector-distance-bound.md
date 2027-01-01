# Distance bound for an independent-entry random vector

**Lemma (Nguyen–O’Rourke, Lemma 7.7).** Fix two complex-valued random variables $x,y$ of unit variance, where $\operatorname{Var}(x)=\mathbb E|x-\mathbb E x|^2$ and likewise for $y$. There exist $\gamma,\varepsilon>0$ such that, for all sufficiently large $n$, the following holds. Let $\xi_1,\ldots,\xi_n$ be independent, with each coordinate distributed as either $x$ or $y$. Let $v\in\mathbb C^n$ be deterministic, and let $H\subseteq\mathbb C^n$ be a deterministic complex linear subspace with $1\le\dim H\le n-n^{1-\gamma}$. Write $R=(\xi_1,\ldots,\xi_n)+v$ and $\operatorname{dist}(R,H)=\inf_{h\in H}\|R-h\|_2$. Then

$$
\mathbb P\!\left(\operatorname{dist}(R,H)\le\frac12\sqrt{n-\dim H}\right)\le\exp(-n^\varepsilon).
$$

In the proof of Lemma 7.6, deleting the column indexed by the row under study separates that row from the other rows restricted to the remaining columns. Conditional on those other rows, the bound applies directly to the distance from the restricted row to their span only on the event that the dimension of this span satisfies the bounds above in the space $\mathbb C^{n-1}$ of the remaining columns. This event can fail: for independent reciprocal pairs each with an atom at $(0,0)$, zero diagonal and no shift, all the other restricted rows vanish with positive probability, and the span is then zero. This is a singular-value estimate in the bulk-law proof, not an estimate on the rightmost eigenvalue.

## Sources

- H. H. Nguyen and S. O’Rourke, “The Elliptic Law,” *International Mathematics Research Notices* 2015(17) (2015), 7620–7689. <https://doi.org/10.1093/imrn/rnu174>. [Preprint](https://arxiv.org/pdf/1208.5883), §7.4, Lemma 7.7, p. 29; application in the proof of Lemma 7.6, pp. 28–29.
