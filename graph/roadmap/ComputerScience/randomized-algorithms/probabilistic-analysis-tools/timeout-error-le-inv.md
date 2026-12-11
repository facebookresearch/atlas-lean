# Timeout error le inv

If `T` is sound for `answer` (`SoundOn`) and $c \ge 0$ satisfies
$E[\mathrm{steps}] \cdot c \le k + 1$, where $E[\mathrm{steps}]$ is the expected number of clock
steps (`DDGTree.expectedCost` at bias $1/2$ with unit charges), then
$P(\mathrm{timeout} \ne \mathrm{answer}) \le c^{-1}$ under `fairClock`, computed in $[0, \infty]$,
so $c = 0$ gives $\infty$. The expected time is never divided by, so it may be zero.
