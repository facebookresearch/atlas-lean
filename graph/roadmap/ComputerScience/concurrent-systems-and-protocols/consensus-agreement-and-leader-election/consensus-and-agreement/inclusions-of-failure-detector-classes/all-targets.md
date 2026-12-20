# Failure detector classes that require strong or eventual strong accuracy

Among the eight
Chandra–Toueg failure detector classes, this indicator holds exactly for $\mathcal P$, $\mathcal Q$,
$\Diamond\mathcal P$ and $\Diamond\mathcal Q$, the classes defined with strong or eventual strong
accuracy, which protect every correct process rather than one.
Strong accuracy ($\mathcal P$, $\mathcal Q$):
at no time is a process that has not crashed suspected by a process that has not crashed. Eventual
strong accuracy ($\Diamond\mathcal P$, $\Diamond\mathcal Q$): from some time on, no correct process
is suspected by a correct process. The other four classes are defined with weak or eventual weak
accuracy, which protect only some fixed correct process.

## Sources

- T. D. Chandra and S. Toueg, *Unreliable failure detectors for reliable distributed systems*, Technical Report TR95-1535, Department of Computer Science, Cornell University, August 1995, §2.3.2, §2.4 and Figure 1 (not read; unverified); the paper appeared in the Journal of the ACM 43(2):225–267, 1996.
