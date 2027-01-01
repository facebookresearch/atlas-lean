# Polynomial-size linear programming under total-variation Lipschitz constraints

Let $(V,d)$ be a finite nonempty metric space, $A$ a finite nonempty outcome set, and $L:V\times A\to\mathbb R$ a fixed loss. Write $n=|V|$, $m=|A|$, and let $\Delta(A)$ be the set of probability laws on $A$. For $P,Q\in\Delta(A)$, put $D_{\mathrm{tv}}(P,Q)=\tfrac12\sum_{a\in A}|P(a)-Q(a)|$. The minimum expected loss for a uniformly drawn input over classifiers $M:V\to\Delta(A)$ satisfying $D_{\mathrm{tv}}(M(x),M(y))\le d(x,y)$ for all $x,y\in V$ is the optimal value of the following LP. Its real variables are $p_{x,a}$ for $(x,a)\in V\times A$ and $s_{x,y,a}$ for $(x,y,a)\in V\times V\times A$. Minimize $n^{-1}\sum_{x\in V}\sum_{a\in A}L(x,a)p_{x,a}$ subject to

$$
\begin{aligned}
p_{x,a}&\ge 0 &&(x\in V,\ a\in A),\\
\sum_{a\in A}p_{x,a}&=1 &&(x\in V),\\
p_{x,a}-p_{y,a}&\le s_{x,y,a} &&((x,y)\in V\times V,\ a\in A),\\
p_{y,a}-p_{x,a}&\le s_{x,y,a} &&((x,y)\in V\times V,\ a\in A),\\
\sum_{a\in A}s_{x,y,a}&\le 2d(x,y) &&((x,y)\in V\times V).
\end{aligned}
$$

Every feasible pair $(p,s)$ yields a classifier $M(x)(a)=p_{x,a}$ satisfying the total-variation bound, since $s_{x,y,a}\ge |p_{x,a}-p_{y,a}|$. Conversely, each classifier satisfying the bound lifts to a feasible pair by taking $p_{x,a}=M(x)(a)$ and $s_{x,y,a}=|p_{x,a}-p_{y,a}|$. The objective equals the classifier's expected loss in both directions. Counting the indexed rows as written, the program has $nm+n^2m$ variables, $n$ equality constraints, and $nm+2n^2m+n^2$ inequality constraints.

## Depends on

- [Individual fairness as a Lipschitz condition](../calibration-fairness-and-language-generation/algorithmic-fairness/is-lipschitz-fair.md)
- [Expected loss of a classifier](../calibration-fairness-and-language-generation/algorithmic-fairness/expected-loss.md)
- [Optimal value of the fairness program](../calibration-fairness-and-language-generation/algorithmic-fairness/fairness-opt.md)
- [Linear program](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/linear-program.md)

## Proof depends on

- [Individual fairness as a linear system with slack variables](../calibration-fairness-and-language-generation/algorithmic-fairness/is-lipschitz-fair-iff-exists-slack.md)
- [The fairness optimum is the optimal value of the slack system](../calibration-fairness-and-language-generation/algorithmic-fairness/fairness-opt-eq-i-inf-slack.md)
- [Number of variables of the slack system](../calibration-fairness-and-language-generation/algorithmic-fairness/card-slack-var.md)
- [Number of constraints of the slack system](../calibration-fairness-and-language-generation/algorithmic-fairness/card-slack-con.md)

## Sources

- Cynthia Dwork, Moritz Hardt, Toniann Pitassi, Omer Reingold, and Richard Zemel, Fairness Through Awareness, ITCS (2012), manuscript dated November 29, 2011, §2.1, Figure 1, equation (5), and Lemma 2.1, p. 5. https://www.cs.toronto.edu/~zemel/documents/fairAwareItcs2012.pdf
