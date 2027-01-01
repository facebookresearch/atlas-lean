# Factorization over the minimal regular model

Let $K$ be a number field with a fixed embedding into $\overline{\mathbb Q}$, let $S=\operatorname{Spec}\mathcal O_K$, and let $X_K$ be a smooth projective geometrically connected curve over $K$ of genus at least one. Suppose $X_K$ has a semistable minimal regular model $\mathcal X$ over $S$.

Let $\mathcal Y$ be any arithmetic surface over $S$ with the same generic fibre $X_K$. Thus $\mathcal Y$ is integral and regular, flat and projective over $S$ of relative dimension one, with geometrically connected fibres. There is a unique birational morphism $\mathcal Y\to\mathcal X$ over $S$ inducing the given identification on the generic fibre. It admits a factorization

$$
\mathcal Y=\mathcal Y_n\longrightarrow\mathcal Y_{n-1}\longrightarrow\cdots\longrightarrow\mathcal Y_0=\mathcal X
$$

in which each map $\mathcal Y_i\to\mathcal Y_{i-1}$ is the blow-up of a closed point on $\mathcal Y_{i-1}$. The identity allows the empty sequence.

## Depends on

- [Regular arithmetic surface](../../../arithmetic-geometry/arakelov-surfaces-and-bogomolov/arakelov-surfaces-and-pairing/regular-arithmetic-surface.md)
- [Arakelov invariants of a curve over $\overline{\mathbb{Q}}$](../../arakelov-invariants-of-curves/arakelov-invariants-of-a-curve.md)

## Proof depends on

- [Domination of the minimal regular model](domination-of-the-minimal-regular-model.md)
- [Point factorization between regular arithmetic surfaces](point-factorization-between-regular-arithmetic-surfaces.md)

## Expansion

Check the convention on the generic identification against the source. Minimality gives the unique proper birational morphism. Apply point factorization to that morphism, with the chosen identification on the generic fibre. The intermediate surfaces are regular. An isomorphism identifies the two models and needs no blow-up.

## Sources

- A. Javanpeykar, [*Polynomial bounds for Arakelov invariants of Belyi curves*](https://msp.org/ant/2014/8-1/ant-v8-n1-p04-s.pdf), *Algebra & Number Theory* 8 (2014), 89–140, proof of Lemma 2.3.1, p. 99, first paragraph (minimality and factorization).
