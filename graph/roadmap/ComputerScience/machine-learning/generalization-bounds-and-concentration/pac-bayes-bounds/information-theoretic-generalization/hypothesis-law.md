# Law of the learned hypothesis

Let $\mathcal Z$ and $\mathcal W$ be measurable spaces, $n \ge 0$ an integer, $\mu$ a measure on $\mathcal Z$ and $\kappa$ a kernel from $\mathcal Z^n$ to $\mathcal W$. Write $P_{S,W}$ for the measure defined in [Joint law of a sample and a learned hypothesis](sample-hypothesis-law.md).

The **law of the learned hypothesis** is the second marginal of $P_{S,W}$. Thus for each measurable $B \subseteq \mathcal W$,

$$
P_W(B) = P_{S,W}(\mathcal Z^n \times B).
$$

For a probability measure $\mu$ and a Markov kernel $\kappa$, this is the probability distribution of the output $W$ when the input $S$ consists of $n$ independent draws from $\mu$, including the empty input when $n=0$.

## Sources

- A. Xu and M. Raginsky, [*Information-theoretic analysis of generalization capability of learning algorithms*](https://proceedings.neurips.cc/paper/2017/file/ad71c82b22f4f65b9398f76d8be4c615-Paper.pdf), Advances in Neural Information Processing Systems 30 (2017), §§3.1 and 3.2, p. 3: the output marginal in the independent pair for $X=S$ and $Y=W$. The definition here also takes the second marginal outside the probability setting.
