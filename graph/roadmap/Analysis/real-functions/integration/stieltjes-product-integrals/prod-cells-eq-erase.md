# Splitting a cell product at the next point

For a finite set $P \subseteq \mathbb{R}$ let $\operatorname{prev}_P(x)$ be the largest element of $P$ below $x$ (or $x$ if there is none). Let $p \notin P$, let $v \in P$ be the least element of $P$ above $p$, and suppose $P$ has an element below $p$. For every $\varphi : \mathbb{R}^2 \to \mathbb{R}$,

$$\prod_{x \in P} \varphi(\operatorname{prev}_P(x), x) = \Bigl(\prod_{x \in P \setminus \{v\}} \varphi(\operatorname{prev}_P(x), x)\Bigr)\, \varphi(\operatorname{prev}_P(p), v).$$
