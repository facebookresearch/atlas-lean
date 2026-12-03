# Diluting a gamble does not change its riskiness

*Setting.* Gambles and the riskiness $R$ are as on [the riskiness index page](riskiness-index-duality-characterization.md); $R(g)$ depends only on the distribution of $g$. For a gamble $g$ and $p \in (0, 1)$, the *diluted gamble* $g^p$ is a random variable that yields $g$ with probability $p$ and $0$ with probability $1 - p$: it takes each value $x \ne 0$ with probability $p\,\mathbb P(g = x)$, and $0$ with probability $p\,\mathbb P(g = 0) + 1 - p$.

**Proposition.** Let $g$ be a gamble and $p \in (0, 1)$.

1. $g^p$ is a gamble and $R(g^p) = R(g)$.
2. For every agent $u$ (a utility function $u : \mathbb R \to \mathbb R$ as on the riskiness index page) and every wealth $w$,

    $$\mathbb E[u(w + g^p)] - u(w) = p\,\big(\mathbb E[u(w + g)] - u(w)\big).$$

    Hence $u$ accepts $g^p$ at $w$ if and only if it accepts $g$ at $w$.

## Depends on

- [The Aumann–Serrano riskiness index and its axiomatic characterization](riskiness-index-duality-characterization.md)

## Proof depends on

None beyond the statement prerequisites.

1. $g^p$ takes finitely many values, a negative one with positive probability, and has mean $p\,\mathbb E[g] > 0$, so it is a gamble. For $a > 0$,

    $$\mathbb E[e^{-a g^p}] = p\,\mathbb E[e^{-a g}] + (1 - p),$$

    which equals $1$ exactly when $\mathbb E[e^{-a g}] = 1$. So the unique positive solutions of the two equations coincide (the riskiness index page), and $R(g^p) = 1/a = R(g)$.

2. $u$ is real-valued on all of $\mathbb R$ and $g$, $g^p$ take finitely many values, so every expectation here is a finite sum. By the definition of $g^p$, $\mathbb E[u(w + g^p)] = p\,\mathbb E[u(w + g)] + (1 - p)\,u(w)$, which is the identity; as $p > 0$, the two differences have the same sign.

The compound page of this card does not apply directly, as the constant $0$ is not a gamble.

## Sources

- R. J. Aumann and R. Serrano, "An economic index of riskiness", *Journal of Political Economy* 116(5) (2008), 810–836, <https://doi.org/10.1086/591947>, Section V.E (diluted gambles), p. 819.
