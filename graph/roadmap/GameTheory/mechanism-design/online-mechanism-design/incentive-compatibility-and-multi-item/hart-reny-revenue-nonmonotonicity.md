# Optimal multi-good revenue is non-monotone

Hart and Reny showed that with two or more goods a seller can be hurt when buyers value the goods more: there are value distributions whose coordinatewise increase strictly lowers the maximal revenue, in sharp contrast with the single-good case.

**Setting.** A seller offers $k$ goods to one buyer with additive values $X=(X_1,\dots,X_k)\in\mathbb{R}^k_+$, a bounded random vector, and utility $X\cdot q-t$ for allocation probabilities $q\in[0,1]^k$ and payment $t$. Let

$$
\mathrm{Rev}(X)=\sup\ \mathbb{E}\bigl[t(X)\bigr]
$$

over all incentive-compatible, individually rational direct mechanisms $(q,t)$, randomized assignments included.

**Theorem (Hart and Reny 2015).** For every $k\ge 2$ there are bounded random value vectors $X$ and $Y$ on a common probability space with $Y_i\ge X_i$ almost surely for every good $i$ (so $Y$ first-order stochastically dominates $X$) but

$$
\mathrm{Rev}(Y)<\mathrm{Rev}(X).
$$

**Remarks.**

- For $k=1$, $\mathrm{Rev}(X)=\sup_p p\Pr(X\ge p)$, which cannot decrease when values increase; the theorem shows this fails as soon as there are two goods.
- The example for $k=2$ is explicit; for $k>2$ add goods valued at zero by both $X$ and $Y$, which leaves both revenues unchanged.
- The source gives conditions that restore monotonicity, among them that the optimal mechanisms are deterministic and symmetric or have submodular prices; they hold with the exact restrictions stated there, including those on the number of goods.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Hart and Reny, Maximal revenue with multiple goods: Nonmonotonicity and other observations, Theoretical Economics 10 (2015), publication record](https://cris.huji.ac.il/en/publications/maximal-revenue-with-multiple-goods-nonmonotonicity-and-other-obs/)
