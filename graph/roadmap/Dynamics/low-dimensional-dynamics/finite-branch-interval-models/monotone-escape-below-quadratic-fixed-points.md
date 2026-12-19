# Monotone escape below the quadratic map's fixed points

**Lemma (Paulin, correction to E.101(3), p. 395).** Let $a>0$ and let $Q_a(x)=ax(1-x)$ for $x\in\mathbb{R}$. If $x<\min\{0,1-1/a\}$, then $(Q_a^n(x))_{n\ge0}$, defined by $Q_a^0(x)=x$ and $Q_a^{n+1}(x)=Q_a(Q_a^n(x))$ for every integer $n\ge0$, decreases strictly and tends to $-\infty$.

**Proof.** For every $y<\min\{0,1-1/a\}$, we have $y<0$ and $a-1-ay>0$, so $Q_a(y)-y=y(a-1-ay)<0$. By induction, the iterates stay below the threshold and decrease strictly. If they had a finite limit, continuity would make that limit a fixed point. But the only fixed-point values are $0$ and $1-1/a$, and both are above the starting point. Thus the sequence tends to $-\infty$.

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), §13.2.3, correction to E.101(2), p. 394 (fixed points), and E.101(3), p. 395 (monotone escape).
