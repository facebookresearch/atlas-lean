# Chow's posterior threshold rule

Let $(X,Y)$ have a probability law on a measurable input space $\mathcal X$ times the discrete set of labels $\{1,\ldots,K\}$, with $K\ge 1$ finite. Write $p_k(x)=\mathbb P(Y=k\mid X=x)$ for the masses of a regular conditional distribution and $M(x)=\max_{1\le k\le K}p_k(x)$.

For a rejection cost $d\ge 0$ in units of the cost of an error, Chow's rule pairs a label map $h^*$ with the rejection indicator

$$
r_d(x)=\begin{cases}
1 & M(x)<1-d,\\
0 & M(x)\ge 1-d.
\end{cases}
$$

Here $h^*:\mathcal X\to\{1,\ldots,K\}$ is a posterior argmax classifier for the law of $Y$ and a conditional law of $X$ given $Y$: a measurable map with $p_{h^*(x)}(x)=M(x)$ for almost every $x$ under the law of $X$, where ties among maximizing labels may be broken by any such measurable choice. Thus the rule reports a most probable label even at equality with the threshold. The value of $h^*$ is not reported on rejected inputs. The rule is specified up to sets of probability zero under the law of $X$.

## Depends on

- [Error, rejection and risk in selective classification](selective-classification-risk.md)
- [Regular conditional distribution (kernel form)](../../../../Probability/foundations/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Posterior argmax classifier](../../supervised-learning/bayes-classifier/is-posterior-argmax.md)

## Proof depends on

None.

## Sources

- H. Narasimhan, A. K. Menon, W. Jitkrittum and S. Kumar, [*Plugin estimators for selective classification with out-of-distribution detection*](https://proceedings.iclr.cc/paper_files/paper/2024/file/d78d68cae595fabadd187b583ee8708e-Paper-Conference.pdf), ICLR 2024 proceedings, §3.1, p. 4, Lemma 3.1 for the accepted label and (6) for the strict rejection test, with $d=c_{\mathrm{in}}/(1-c_{\mathrm{in}})$.
- Original rule: C. K. Chow, [*On optimum recognition error and reject tradeoff*](https://doi.org/10.1109/TIT.1970.1054406), IEEE Transactions on Information Theory 16(1) (1970), §§II–III (not read; unverified).
