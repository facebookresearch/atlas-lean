# Timeout error mul le

If `T` is sound for `answer` (`SoundOn`), then for every budget $k$ and every `fallback`,
$(k + 1)\,P(\mathrm{timeout} \ne \mathrm{answer}) \le E[\mathrm{steps}]$, where $P$ is the fair coin
stream `fairClock` and $E[\mathrm{steps}]$ is the expected number of clock steps
(`DDGTree.expectedCost` at bias $1/2$ with unit charges). The budget $k = 0$ is included.
