# Least number of signed intervals summing to an integer vector

Let $n\ge0$ and $w\in\mathbb Z^n$, and put $w_0=w_{n+1}=0$. For an interval $I=\{s,\dots,t\}$ of positions, $1\le s\le t\le n$, let $1_I\in\mathbb Z^n$ be its indicator vector. The least number $k$ of terms in a representation

$$
w=\sum_{j=1}^k\varepsilon_j1_{I_j}\qquad(\varepsilon_j\in\{1,-1\},\ I_j\text{ intervals})
$$

is

$$
k_{\min}(w)=\frac12\sum_{i=0}^{n}|w_{i+1}-w_i| ,
$$

which is a natural number. For $w=0$ the minimum is $0$, with the empty sum. This includes the case $n=0$, in which there are no intervals.

## Depends on

None.

## Proof depends on

None.

## Related results

- [The MEDICC distance between profiles without null positions](../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/multi-copy-copy-number-profile-transformation/mdc-distance-without-null-positions.md), an application to copy-number profiles

## Expansion

The upper bound removes one interval at a time from the places where $w$ has its largest value. Look for a published statement and cite it with an exact place.

## Sources

- The statement and its proof are derived here.
