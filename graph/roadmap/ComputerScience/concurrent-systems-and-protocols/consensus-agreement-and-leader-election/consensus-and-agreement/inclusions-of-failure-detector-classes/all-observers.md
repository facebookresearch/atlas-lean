# Failure detector classes that require strong completeness

Among the eight Chandra–Toueg
failure detector classes, this indicator holds exactly for $\mathcal P$, $\mathcal S$,
$\Diamond\mathcal P$ and $\Diamond\mathcal S$, the classes defined with strong completeness: from
some time on, every correct process permanently suspects every process that crashes. The other four,
$\mathcal Q$, $\mathcal W$, $\Diamond\mathcal Q$ and $\Diamond\mathcal W$, are defined with weak
completeness: from some time on, some correct process, which may depend on the crashed process,
permanently suspects each process that crashes.

## Sources

- T. D. Chandra and S. Toueg, *Unreliable failure detectors for reliable distributed systems*, Technical Report TR95-1535, Department of Computer Science, Cornell University, August 1995, §2.3.1, §2.4 and Figure 1 (not read; unverified); the paper appeared in the Journal of the ACM 43(2):225–267, 1996.
