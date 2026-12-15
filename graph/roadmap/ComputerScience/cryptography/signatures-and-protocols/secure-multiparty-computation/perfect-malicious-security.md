# Perfect security against static malicious adversaries

For an $n$-party functionality $f$ and an $n$-party protocol $\pi$, say that
$\pi$ is *$t$-secure for $f$* if, for every probabilistic real-model adversary
$A$, there is an ideal-model adversary $S$ of comparable complexity such that,
for every fixed corrupted set $I \subseteq [n]$ with $|I| \le t$, every
compatible input vector and every auxiliary input, the joint distributions of
the adversary's view and the honest parties' outputs in the real and ideal
executions are identical.

The real model is synchronous, with private point-to-point channels and an
authenticated broadcast channel.  In the ideal model all parties send inputs
to an incorruptible trusted party and every honest party receives its prescribed
output; the ideal adversary may replace the corrupted parties' inputs but cannot
abort the honest parties' outputs.  Thus this notion includes guaranteed output
delivery.

## Depends on

None.

## Sources

- Gilad Asharov and Yehuda Lindell, "A Full Proof of the BGW Protocol for Perfectly Secure Multiparty Computation", *Journal of Cryptology* 30(1):58–151, 2017, §2.2, Definition 2.3, pp. 65–67 ([DOI 10.1007/s00145-015-9214-4](https://doi.org/10.1007/s00145-015-9214-4)).
