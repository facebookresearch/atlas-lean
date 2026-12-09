
# Directed search market with several applications per worker

A measure $b > 0$ of identical workers and a unit measure of identical firms, each with one vacancy, meet in four stages:

1. firms post wages $w \in [0, 1]$;
2. each worker observes the wages and sends $N \ge 1$ applications;
3. each firm with applicants offers its job to one of them at random;
4. each worker with offers accepts the highest wage, breaking ties at random.

A match produces $1$, the worker earns $w$, and the firm gets $1 - w$. Workers use a common anonymous mixed strategy. At a posted wage $w$, applications arrive as a Poisson number with mean $\lambda(w)$, the *queue length*. A firm then has an applicant with probability $q(w) = 1 - e^{-\lambda(w)}$, and an application to $w$ yields an offer with probability

$$p(w) = \frac{1 - e^{-\lambda(w)}}{\lambda(w)}.$$

A worker who applies to wages $w_1 \le \dots \le w_N$, with independent outcomes, has expected utility

$$U(w_1, \dots, w_N) = \sum_{k=1}^{N} p(w_k)\, w_k \prod_{l > k} \bigl(1 - p(w_l)\bigr),$$

and a firm posting $w$ earns $q(w)\, (1 - \psi(w))\, (1 - w)$, where $\psi(w)$ is the probability that its chosen applicant accepts another offer. The source's notion of equilibrium also requires queue lengths at wages that are not posted; it is not used on the pages of this card.

## Expansion

Statement prerequisites:

None: the definition is stated directly in terms of real functions and probabilities; it uses no other page of the graph.

Proof prerequisites:

None: this page is a definition and states no result to prove.

## Sources
- M. Galenianos and P. Kircher, "Directed search with multiple job applications", *Journal of Economic Theory* 144(2):445–471, 2009, <https://doi.org/10.1016/j.jet.2008.06.007> (version read: the authors' accepted manuscript in LSE Research Online, <https://researchonline.lse.ac.uk/id/eprint/29702/>): Section 2 (the environment, (1)–(4), Definition 2.1). The source evaluates queue lengths at wages that are not posted through a vanishing measure of noise firms; that construction and the equilibrium notion built on it are planned statements of this card.
