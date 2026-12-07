# p-score of a basic relation

This page is about binarized expression data in which any bit can be misclassified. For one target gene, one pair of input genes and one basic prerequisite relation, it defines a score that measures how well the relation explains the observed counts.

**Setting.** Genes $v_1,\dots,v_n$ take states in $\{0,1\}$ (off/on). Writing $v_i'$ for the state of $v_i$ at $t+1$, each sample is an input/output pair (expression profile at $t$, profile at $t+1$). The dual of a state $z$ is $\bar z = 1-z$. A Boolean function $g$ of input genes is a *prerequisite* for a target $z$, written $g\prec z$, when the on-status of $g$ at time $t$ is necessary for the on-status of $z$ at time $t+1$. For target $v_i$ and input pair $(v_j,v_h)$, a *cell* $abc$ is a value $(a,b,c)\in\{0,1\}^3$ of $(v_j, v_h, v_i')$. The eight basic relations are $(\ell_j \text{ or } \ell_h)\prec v_i'$ and $(\ell_j \text{ or } \ell_h)\prec \bar v_i'$, with $\ell_j\in\{v_j,\bar v_j\}$ and $\ell_h\in\{v_h,\bar v_h\}$. Each forbids exactly one cell, namely the input $(a,b)$ that makes the clause false paired with output $c = 1$ (or $c = 0$ for $\bar v_i'$). Its hypothesis is $q_{abc} = 0$ for that cell, where $q_{abc}$ is defined below.

**Noisy data.** Let $I_{ij}$ and $O_{ij}$ be the true values of gene $j$ in sample $i$ at $t$ (input) and at $t+1$ (output), and let $I_{ij}^*$ and $O_{ij}^*$ be the observed values. Assume every input bit $I_{ij}$ and output bit $O_{ij}$ is flipped independently with misclassification probability $p$:

$$I_{ij}^* = \begin{cases} I_{ij} & \text{w.p. } 1-p,\\ 1 - I_{ij} & \text{w.p. } p,\end{cases}\qquad O_{ij}^* = \begin{cases} O_{ij} & \text{w.p. } 1-p,\\ 1 - O_{ij} & \text{w.p. } p.\end{cases}$$

Let $m_{i_1i_2i_3}$ be the number of samples whose true cell is $i_1i_2i_3$. The true triple counts $(m_{000},\dots,m_{111})$ are multinomial with cell probabilities $q_{i_1i_2i_3}$. The joint probability that a sample's true cell is $i_1i_2i_3$ and its observed cell is $j_1j_2j_3$ is

$$q_{i_1i_2i_3,\,j_1j_2j_3} = p^{I(i,j)}(1-p)^{3 - I(i,j)}\,q_{i_1i_2i_3}, \qquad I(i,j) = \sum_{k=1}^{3}|i_k - j_k| ,$$

so that $\sum_{j}q_{i_1i_2i_3,\,j_1j_2j_3} = q_{i_1i_2i_3}$. The conditional probability that true cell $i_1i_2i_3$ is observed as $j_1j_2j_3$ is $p^{I(i,j)}(1-p)^{3-I(i,j)}$.

Let $m_{i_1i_2i_3,\,j_1j_2j_3}$ be the number of samples whose true cell is $i_1i_2i_3$ and whose observed cell is $j_1j_2j_3$. The observed counts are $n_{j_1j_2j_3} = \sum_{i}m_{i_1i_2i_3,\,j_1j_2j_3}$. The complete-data log-likelihood is

$$L = \sum_{i_1,i_2,i_3,j_1,j_2,j_3 = 0,1} m_{i_1i_2i_3,\,j_1j_2j_3}\log q_{i_1i_2i_3,\,j_1j_2j_3},$$

and the E-step imputes the split counts

$$\mathbb E\big(m_{i_1i_2i_3,\,j_1j_2j_3}\mid n_{j_1j_2j_3}\big) = \frac{n_{j_1j_2j_3}\,q_{i_1i_2i_3,\,j_1j_2j_3}}{\sum_{i'_1i'_2i'_3 = 0,1} q_{i'_1i'_2i'_3,\,j_1j_2j_3}} .$$

EM, the expectation-maximization algorithm, alternates this E-step with an M-step. The M-step maximizes the conditional expectation of $L$ over $p$ and $q$.

**Definition.** For each of the eight hypotheses $q_{abc} = 0$ (one per basic relation), the relation's *$p$-score* is the maximum likelihood estimate of $p$ under that constraint, and EM is used to compute it: the smaller the score, the better the relation explains the data.

EM increases the likelihood at every step, but it can stop at a fixed point that is not the constrained maximum. For example, forbid cell $001$, observe only $000$, and start from $p = 1/2$ with the mass of $q$ split equally between $000$ and $111$. So the EM output is an estimate of the score, not the score itself. Relations with scores under a threshold are kept, and the threshold is chosen by maximum compatibility (the largest threshold whose kept relations contain no conflict).

## Expansion

The misclassification model treats binarized microarray calls as noisy. Each zero-cell hypothesis can only be reconciled with data that fall in its forbidden cell by attributing them to flips. So a true relation yields a small fitted $p$, and a false one a large $p$. On $100$ samples simulated from a three-gene network with $p = 0.05$, the first conflict appeared at threshold $0.138$. The relations scoring below it reconstructed the generating network exactly. On $41$ yeast expression experiments, the reconstructed Cat8 gluconeogenesis pathway agreed with the known regulation.

## Sources

- T.-H. Chueh, H. H.-S. Lu, "Inference of biological pathway from gene expression profiles by time delay boolean networks", PLoS ONE 7(8) (2012) e42095, section Identification Algorithm with Noisy Array, Equations (1)-(5) and Table 5, <https://doi.org/10.1371/journal.pone.0042095>, PMCID PMC3432056.
