# Chow's posterior threshold rule

Let $(X,Y)$ have a probability law on a measurable input space $\mathcal X$ times the discrete set of labels $\{1,\ldots,K\}$, with $K\ge 1$ finite. Write $p_k(x)=\mathbb P(Y=k\mid X=x)$ for the masses of a regular conditional distribution and $M(x)=\max_{1\le k\le K}p_k(x)$.

For a rejection cost $d\ge 0$ in units of the cost of an error, Chow's rule pairs a label map $h^*$ with the rejection indicator

$$
r_d(x)=\begin{cases}
1 & M(x)<1-d,\\
0 & M(x)\ge 1-d.
\end{cases}
$$

Fix an order on the labels. For the chosen conditional distribution of $Y$ given $X$ under this joint law, take $h^*(x)$ to be the first label $k$ in that order with $p_k(x)=M(x)$. This fixes the measurable label map even when several labels maximize the posterior. The rule reports $h^*(x)$ at $M(x)=1-d$ but reports no label on rejected inputs. The rule is specified up to sets of probability zero under the law of $X$.

## Depends on

- [Error, rejection and risk in selective classification](selective-classification-risk.md)
- [Regular conditional distribution (kernel form)](../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)

## Proof depends on

- [Existence of a posterior argmax classifier](../../supervised-learning/bayes-classifier/exists-is-posterior-argmax.md)

## Sources

- Label tie convention: the first-maximizer construction in the proof of `exists_isPosteriorArgmax` in `library/CSLibExt/MachineLearning/Generative/BayesClassifier.lean`.
- H. Narasimhan, A. K. Menon, W. Jitkrittum and S. Kumar, [*Plugin estimators for selective classification with out-of-distribution detection*](https://proceedings.iclr.cc/paper_files/paper/2024/file/d78d68cae595fabadd187b583ee8708e-Paper-Conference.pdf), ICLR 2024 proceedings, §3.1, p. 4, Lemma 3.1 for the accepted label and (6) for the strict rejection test, with $d=c_{\mathrm{in}}/(1-c_{\mathrm{in}})$.
- Original rule: C. K. Chow, [*On optimum recognition error and reject tradeoff*](https://doi.org/10.1109/TIT.1970.1054406), IEEE Transactions on Information Theory 16(1) (1970), §§II–III (not read; unverified).
