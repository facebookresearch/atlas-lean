# Sample-ancestor law given population ancestors

This page asks how many ancestors a finite sample from a Feller diffusion population has at an earlier time. It conditions on the number of ancestors that the whole population has at that earlier time.

Let $(X(\tau))_{\tau\in[0,t]}$ be a Feller diffusion with parameter $\alpha\in\mathbb R$, that is, with generator $\mathcal L=\tfrac12x\,\partial^2/\partial x^2+\alpha x\,\partial/\partial x$, and with the genealogy that it gets as a limit of birth-death or Galton-Watson processes. For $s\in[0,t]$, $A_\infty(s)$ is the number of ancestors at time $t-s$ of the whole population $X(t)$. For an integer $n\ge1$, $A_n(s)$ is the number of ancestors at time $t-s$ of a sample of size $n$ taken from the population at time $t$. The integers $l$ and $k$ satisfy $l\ge1$ and $1\le k\le l$.

**Lemma.** Conditional on $A_\infty(s)=l$ ancestors of the whole population at time $t-s$, a sample of size $n$ taken at time $t$ has $k\le l$ ancestors at time $t-s$ with probability

$$\mathbb P(A_n(s)=k\mid A_\infty(s)=l)=\binom lk\frac{n!}{l_{(n)}}\binom{n-1}{k-1},$$

independent of $X(0)$ and $X(t)$, where $l_{(n)}=l(l+1)\cdots(l+n-1)$.

## Depends on

- [Feller diffusion ancestors and family sizes](feller-diffusion-ancestors-and-family-sizes.md)

## Proof depends on

None.

## Proof idea

The sampling formula is a general property of exchangeable binary trees, applied to the Feller genealogy.

## Sources

- C. J. Burden and R. C. Griffiths, "The Feller diffusion conditioned on a single ancestral founder", Theoretical Population Biology 166 (2025), 1–15, <https://doi.org/10.1016/j.tpb.2025.09.001>. Numbering as in the preprint arXiv:2504.19428v3, <https://arxiv.org/abs/2504.19428v3>: Lemma 1.
