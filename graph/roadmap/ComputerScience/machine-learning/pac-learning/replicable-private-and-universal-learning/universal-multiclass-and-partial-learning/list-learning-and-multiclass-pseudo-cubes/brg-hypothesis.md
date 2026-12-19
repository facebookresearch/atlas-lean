# The BRG condition for a hypothesis

Let $X$ and $Y$ be measurable spaces, $D$ a measure on $X \times Y$, $h : X \to Y$ a hypothesis, $\gamma \in \mathbb R$ and $k$ a nonnegative integer. A list function $\mu : X \to Y^k$ assigns $k$ labels to each $x$. Write $y \in \mu(x)$ if at least one entry equals $y$; repetitions are allowed.

The **better-than-random-guess (BRG) condition** for $h$ with margin $\gamma$ relative to $\mu$ on $D$ is

$$
D_{\mathbb R}(\{(x,y) : h(x)=y\}) \ge \left(\frac{1}{k}+\gamma\right) D_{\mathbb R}(\{(x,y) : y \in \mu(x)\}).
$$

Here $D_{\mathbb R}(A)$ is the outer measure of $A$ as a real number, with infinite measure read as zero. For $k=0$ the lists are empty and $1/0$ denotes zero. For a probability distribution, $k \ge 2$ and $\gamma>0$, the benchmark adds the margin to $1/k$, the chance of guessing a specified list position uniformly, and weights the result by the mass of examples whose label appears in the list. The left side counts all correct predictions, not just those on that set.

## Sources

- N. Brukhim, A. Daniely, Y. Mansour and S. Moran, [*Multiclass Boosting: Simple and Intuitive Weak Learning Criteria*](https://proceedings.neurips.cc/paper_files/paper/2023/file/050f8591be3874b52fdac4e1060eeb29-Paper-Conference.pdf), NeurIPS 2023, §1.1, Definition 1, equation (1), p. 3; [arXiv:2307.00642v1](https://arxiv.org/pdf/2307.00642v1), Definition 1, equation (1), p. 3. The paper gives the distribution case. The extension to arbitrary measures and the conventions at infinity and zero are part of this definition.
