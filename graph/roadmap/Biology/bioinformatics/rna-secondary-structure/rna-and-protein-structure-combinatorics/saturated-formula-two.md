# Binomial formula for saturated 2-regular simple stacks

`saturatedFormulaTwo n k` is

$$\frac{1}{k+1}\sum_{t=1}^{k+1}\binom{k+1}{t}\binom{2t+k-1}{t-1}\binom{t}{n-2k-t},$$

where $\binom{t}{n-2k-t}$ is `intChoose`, so it is $0$ when $n - 2k - t < 0$.

## Sources

- Guo, Jin, Sun and Weng, arXiv:2112.13087 (2021), Corollary 1, equation (3.4).
