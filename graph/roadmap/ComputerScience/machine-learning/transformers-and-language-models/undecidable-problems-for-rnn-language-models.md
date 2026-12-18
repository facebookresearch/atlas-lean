# Consistency, best string, equivalence and minimization of RNN language models are undecidable

A single-layer recurrent neural network with ReLU activations and softmax predictions assigns a weight to every string, the product of its next-token probabilities. Whether these weights sum to $1$, whether some string has weight above a threshold, whether two networks agree, and whether fewer neurons suffice are all undecidable.

**Setting (Chen, Gilroy, Maletti, May and Knight).** Let $\Sigma$ be an alphabet and $\dashv \notin \Sigma$ an end marker (the source writes a dollar sign), $\Sigma_{\dashv} = \Sigma \cup \{\dashv\}$. A *single-layer RNN* $R = \langle \Sigma, N, h_{-1}, W, W', E, E' \rangle$ has a finite set $N$ of neurons, an initial vector $h_{-1} \in \mathbb{Q}^N$, a transition matrix $W \in \mathbb{Q}^{N \times N}$, bias vectors $W'_a \in \mathbb{Q}^N$ for $a \in \Sigma_{\dashv}$, a prediction matrix $E \in \mathbb{Q}^{\Sigma_{\dashv} \times N}$ and a prediction bias $E' \in \mathbb{Q}^{\Sigma_{\dashv}}$. On input $s = s_1 \cdots s_n$, with $s_0 = s_{n+1} = \dashv$, the hidden states are $h_{s,t} = \sigma(W h_{s,t-1} + W'_{s_t})$ for $0 \le t \le n$, where $\sigma$ is the componentwise ReLU $v \mapsto \max(0, v)$, and the next-token distribution is $\mathrm{softmax}(E h_{s,t} + E')$, where $\mathrm{softmax}(p)(a) = e^{p(a)} / \sum_{a' \in \Sigma_{\dashv}} e^{p(a')}$. The RNN computes the weighted language

$$
R(s) = \prod_{t=0}^{n} \mathrm{softmax}(E h_{s,t} + E')(s_{t+1}).
$$

$R$ is *consistent* if $\sum_{s \in \Sigma^*} R(s) = 1$.

**Theorem (Chen, Gilroy, Maletti, May and Knight).** The following problems are undecidable:

1. *consistency*: given an RNN $R$, is $R$ consistent?
2. *best string*: given an RNN $R$ and a rational $c \in (0, 1)$, is there $s \in \Sigma^*$ with $R(s) > c$?
3. *equivalence*: given RNNs $R$ and $R'$, is $R(s) = R'(s)$ for all $s \in \Sigma^*$?
4. *minimization*: given an RNN $R$ and $n \in \mathbb{N}$, is there an RNN with at most $n$ neurons computing the same weighted language?

## Expansion

A good expansion adds a page for the simulation of a deterministic Turing machine by a recurrent network, the source's Theorem 4, which it takes from Theorem 2 of H. T. Siegelmann and E. D. Sontag, "On the computational power of neural nets", *Journal of Computer and System Sciences* 50(1) (1995), 132–150, and links it under Proof depends on; the source calls its undecidability results "upshots of the Turing-completeness of RNN (Siegelmann and Sontag, 1995)" (Section 7).

## Depends on

- [Softmax](../attention-and-low-rank-adaptation/softmax-attention-basics/softmax.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Halting is undecidable](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Remarks

**The source's version.** Chen, Gilroy, Maletti, May and Knight state the four results as Theorem 6, "The consistency problem for RNNs is undecidable" (italics not reproduced); Theorem 8, "The best string problem for RNNs is undecidable" (italics not reproduced); Theorem 12, "The equivalence problem for RNNs is undecidable" (italics not reproduced); and Theorem 13, "RNN minimization is undecidable" (italics not reproduced).

**The source's claims beyond the statement above.**

On the best string they write: "We show that no computable bound on the length of the best string can exist, so its length can surpass all reasonable bounds." (Section 4). For consistent RNNs they state Theorem 9, "The consistent best string problem for RNNs is decidable" (italics not reproduced), and Theorem 11, "Identifying the best string of polynomial length in a consistent RNN is NP-complete" (italics not reproduced).

## Sources

- Yining Chen, Sorcha Gilroy, Andreas Maletti, Jonathan May and Kevin Knight, *Recurrent Neural Networks as Weighted Language Recognizers*, Proceedings of NAACL-HLT 2018, Volume 1, Association for Computational Linguistics, 2018, pp. 2261–2271, https://doi.org/10.18653/v1/N18-1205; Definitions 1 and 2, Theorems 6, 8, 9, 11, 12 and 13 and Section 4, read in the open-access copy at https://aclanthology.org/N18-1205.pdf, from which the quotations under Remarks are taken, and in arXiv:1711.05408v2.
