# The binary case of the BRG condition

Let $X$ be a measurable space and let $\mathbb B = \{\mathrm{false},\mathrm{true}\}$ be the discrete space of two labels, identified with $0$ and $1$. Let $D$ be a probability measure on $X \times \mathbb B$, $h : X \to \mathbb B$ a hypothesis and $\gamma \in \mathbb R$. Give each point $x$ the list $\mu(x)=(\mathrm{false},\mathrm{true})$.

Then $h$ satisfies [The BRG condition for a hypothesis](brg-hypothesis.md) with margin $\gamma$ relative to $\mu$ on $D$ if and only if

$$
D(\{(x,y) : h(x)=y\}) \ge \frac{1}{2}+\gamma,
$$

where $D$ on a set denotes its outer measure. For $\gamma>0$ this is the classical binary weak learning threshold.

## Sources

- N. Brukhim, A. Daniely, Y. Mansour and S. Moran, [*Multiclass Boosting: Simple and Intuitive Weak Learning Criteria*](https://proceedings.neurips.cc/paper_files/paper/2023/file/050f8591be3874b52fdac4e1060eeb29-Paper-Conference.pdf), NeurIPS 2023, §1, p. 2 and Definition 1, equation (1), p. 3; [arXiv:2307.00642v1](https://arxiv.org/pdf/2307.00642v1), §1, p. 2 and Definition 1, equation (1), p. 3, for the binary special case of the condition. The displayed equivalence is derived here.
