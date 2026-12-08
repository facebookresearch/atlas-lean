# Gentle measurement lemma

Let $\rho$ be a density operator on a finite-dimensional complex Hilbert space and $E$ a positive semidefinite operator with $E \preceq I$ and $\mathrm{Tr}(E\rho) > 0$. Then

$$
F\!\left(\rho, \frac{\sqrt E \rho \sqrt E}{\mathrm{Tr}(E\rho)}\right) \ge \sqrt{\mathrm{Tr}(E\rho)},
$$

where $F(P, Q) = \|\sqrt P\sqrt Q\|_1$ is the fidelity.

## Remarks

**The source's version.** Watrous states it as "Winter's gentle measurement lemma": "let $\rho \in \mathrm{D}(\mathcal{X})$ be a density operator, and let $P \in \mathrm{Pos}(\mathcal{X})$ be a positive semidefinite operator satisfying $P \le \mathbb{1}_{\mathcal{X}}$ and $\langle P, \rho\rangle > 0$. It holds that $F\big(\rho, \frac{\sqrt{P}\rho\sqrt{P}}{\langle P, \rho\rangle}\big) \ge \sqrt{\langle P, \rho\rangle}$" (Corollary 3.15, (3.88)), with $F(P, Q) = \|\sqrt{P}\sqrt{Q}\|_1$ (Definition 3.11, (3.64)).

Winter's lemma bounds the unnormalized operator: "Let $\rho$ be a state, and $X$ a positive operator with $X \le 1$ and $1 - \mathrm{Tr}(\rho X) \le \lambda \le 1$. Then $\|\rho - \sqrt{X}\rho\sqrt{X}\|_1 \le \sqrt{8\lambda}$." (Lemma 9). Aaronson states it with the trace distance $\|\rho-\sigma\|_{\mathrm{tr}} = \frac12\sum_i|\lambda_i|$, the $\lambda_i$ being the eigenvalues of $\rho - \sigma$: "Let $\rho$ be a mixed state, and let $E$ be a two-outcome measurement such that $\mathrm{Tr}(E\rho) \ge 1-\varepsilon$. Then after we apply $E$ to $\rho$, assuming $E$ accepts, we can recover a post-measurement state $\widetilde{\rho}$ such that $\|\widetilde{\rho}-\rho\|_{\mathrm{tr}} \le 2\sqrt{\varepsilon}$." (Section 3, Lemma 11).

## Proof sketch

As in the source: for positive semidefinite $P, Q$ one has $F(P, QPQ) = \langle P, Q\rangle$ (Proposition 3.14), so $F(\rho, \sqrt E\rho\sqrt E) = \mathrm{Tr}(\sqrt E\rho)$, and dividing the second argument by $\mathrm{Tr}(E\rho)$ divides the fidelity by $\sqrt{\mathrm{Tr}(E\rho)}$. Since $0 \preceq E \preceq I$ gives $\sqrt E \succeq E$, $\mathrm{Tr}(\sqrt E\rho) \ge \mathrm{Tr}(E\rho)$, and the bound follows.

## Expansion

Derived here, not stated in the sources: if moreover $\mathrm{Tr}(E\rho) \ge 1 - \eta$, then

$$
\left\| \rho - \frac{\sqrt E \rho \sqrt E}{\mathrm{Tr}(E\rho)} \right\|_1 \le 2\sqrt{\eta},
$$

since the [Fuchs–van de Graaf inequalities](../fuchsvan-de-graaf-inequalities.md) give $\frac12\|\rho - \sigma\|_1 \le \sqrt{1 - F(\rho,\sigma)^2}$ for density operators (Watrous, Theorem 3.33), and the lemma gives $F(\rho, \sigma)^2 \ge \mathrm{Tr}(E\rho) \ge 1 - \eta$ for $\sigma = \sqrt E\rho\sqrt E/\mathrm{Tr}(E\rho)$; the left-hand side is twice the [trace distance](../density-matrices-and-fidelity/trace-norm-and-trace-distance.md). The hypothesis $\mathrm{Tr}(E\rho) > 0$ is needed for $\sigma$ to be defined, and $\mathrm{Tr}(E\rho) \ge 1 - \eta$ does not give it when $\eta \ge 1$: for a qubit with $\rho = |0\rangle\langle 0|$, $E = |1\rangle\langle 1|$ and $\eta = 1$, one has $\mathrm{Tr}(E\rho) = 0$.

## Depends on

- [Fidelity of positive semidefinite matrices](../density-matrices-and-fidelity/root-fidelity.md)

## Sources

- John Watrous, *The Theory of Quantum Information*, Cambridge University Press (2018), Section 3.2, Corollary 3.15 (with Proposition 3.14 and Theorem 3.33). The published edition of the draft cited next. Locators and quotations are those of that draft.
- John Watrous, *The Theory of Quantum Information*, author's draft (2018), Section 3.2, Corollary 3.15, p. 143, <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>.
- Andreas Winter, "Coding theorem and strong converse for quantum channels", *IEEE Transactions on Information Theory* 45(7) (1999). The refereed version of the preprint cited next. Locators and quotations are those of arXiv:1409.2536v1.
- Andreas Winter, "Coding theorem and strong converse for quantum channels", preprint arXiv:1409.2536v1 (2014), Lemma 9, <https://arxiv.org/abs/1409.2536>.
- Scott Aaronson, "Shadow tomography of quantum states", STOC (2018), *SIAM Journal on Computing* 49(5) (2020). The refereed version of the preprint cited next. Locators and quotations are those of arXiv:1711.01053v2.
- Scott Aaronson, "Shadow tomography of quantum states", preprint arXiv:1711.01053v2 (2018), Section 3, Lemma 11, <https://arxiv.org/abs/1711.01053>.
