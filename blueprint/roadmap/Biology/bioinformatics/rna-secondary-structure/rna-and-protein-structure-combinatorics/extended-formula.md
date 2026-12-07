# Formula for saturated extended 2-regular simple stacks

`extendedFormula n k` is

$$\sum_{t=1}^{k+1}\sum_{i=1}^{4}\binom{k+1}{t}\binom{2t+k}{t-1}\binom{t}{n-2k-2-t+i}
P_i(k,t),$$

with $P_1, \dots, P_4$ the weights `extendedP1`, ..., `extendedP4` and $\binom{t}{n-2k-2-t+i}$
given by `intChoose`, so it is $0$ when $n - 2k - 2 - t + i < 0$.

## Sources

- Guo, Jin, Sun and Weng, arXiv:2112.13087 (2021), Theorem 1, equation (1.3).
