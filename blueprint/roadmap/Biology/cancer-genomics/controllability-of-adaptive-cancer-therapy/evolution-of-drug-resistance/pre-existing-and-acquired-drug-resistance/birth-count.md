# Birth-count estimate `B(T)`

For per-capita birth rate `b`, death rate `d`, `N₀` cells at
time `0` and time `T`, `birthCount b d T N₀` is `b N₀ m(T) / (b - d)`, where `m(T)` is the mean
size at time `T` of the linear birth–death population started from one individual, written as
the sum `∑' n, n * prob b d T n` (`MathlibExt.Probability.LinearBirthDeath.prob`); that mean
is `e^{(b-d)T}` (`MathlibExt.Probability.LinearBirthDeath.hasSum_mul_prob`), so this is the
count `b N₀ e^{(b-d)T} / (b - d)` (`acquisition_approx`). Hata et al. call it "the number of
birth events from day 0 to the end of the experiment". Meaningful for `0 ≤ d < b` and `0 ≤ T`.

## Sources

- A. N. Hata, M. J. Niederst, H. L. Archibald et al., Nat. Med. 22 (2016), 262–269, Online Methods ("Mathematical modeling of evolution of T790M from drug tolerant cells").
