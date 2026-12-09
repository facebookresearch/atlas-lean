# Likelihood of variant proportions in pooled viral sequencing

**Model.** A pooled sample (for example wastewater) contains a mixture of $v$ viral variants with unknown proportions $w = (w_1, \dots, w_v)$ in the simplex

$$
\mathcal{S} = \Big\{w : 0 \le w_j \le 1,\ \sum_{j=1}^v w_j = 1\Big\}.
$$

At each of $s$ marker polymorphisms, the sequencing reads give $c_i^a$ reads with the alternate allele and $c_i^r$ with the reference allele; coverage $c_i^a + c_i^r$ may differ between sites. A **signature matrix** $P = (P_{ij})$ records the probability $P_{ij}$ that a read from variant $j$ carries the alternate allele at polymorphism $i$, estimated from curated genomes of each variant. Reads are drawn independently. A read at site $i$ comes from variant $j$ with probability $w_j$ and then carries the alternate allele with probability $P_{ij}$, so the alternate-allele probability at site $i$ is the mixture $\sum_j P_{ij} w_j$. The latent read-to-variant assignments $Z^a_{ij}, Z^r_{ij}$ satisfy $\sum_j Z^a_{ij} = c^a_i$ and $\sum_j Z^r_{ij} = c^r_i$.

**Lemma (likelihood).** For a sample with counts $(c_i^a, c_i^r)_{i \le s}$ and signature matrix $P$, the log-likelihood of the variant proportions is, up to an additive constant,

$$
\ell(w) = \sum_{i=1}^s c_i^a \log\Big(\sum_{j=1}^v P_{ij} w_j\Big) + \sum_{i=1}^s c_i^r \log\Big(1 - \sum_{j=1}^v P_{ij} w_j\Big)
$$

(with $\log 0 = -\infty$ and $0 \log 0 = 0$).

## Remarks

The source's Lemma 2 states that "the function $\ell : \mathcal S \to \mathbb R$ defined in Lemma 1 is concave" (Section 3.4), and its proof, in Appendix A, computes the Hessian of $\ell$. As stated this fails, since $\ell$ is not real-valued on all of $\mathcal S$: it takes the value $-\infty$ on part of $\mathcal S$ as soon as some $P_{ij} = 0$ at a site with $c_i^a > 0$, or some $P_{ij} = 1$ at a site with $c_i^r > 0$. For $v = s = 2$, $P = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ and $c^a = c^r = (1, 0)$, $\ell(w) = \log w_1 + \log w_2$, which is $-\infty$ at both vertices of $\mathcal S$.

## Expansion

Conditionally on the coverage, the alternate count at site $i$ is binomial with success probability $p_i(w) = (Pw)_i$, and independence across sites gives $\ell$.

## Sources

- Renan Valieris, Rodrigo Drummond, Alexandre Defelicibus, Emmanuel Dias-Neto, Rafael A. Rosales and Israel Tojal da Silva, "A mixture model for determining SARS-Cov-2 variant composition in pooled samples", Bioinformatics 38(7) (2022) 1809–1815, Section 2 (variant composition model, Lemma 1, Eq. (3)), Section 3.4 (likelihood maximization, Lemma 2) and Appendix A (their proofs), <https://doi.org/10.1093/bioinformatics/btac047>; preprint arXiv:2110.01117v1 (2021), Section 2 (Lemma 1, Eq. (3), p. 4) and Section 3.4 (Lemma 2, p. 5), <https://doi.org/10.48550/arXiv.2110.01117>.
