# Set inclusions among the Chandra–Toueg failure detector classes

Fix $n \ge 1$ processes,
crash patterns (growing sets of crashed processes over discrete time) in which at least one process
never crashes, and detectors, each assigning to every crash pattern a set of permitted suspicion
histories. For two of the eight Chandra–Toueg classes $a$ and $b$, every detector of class $a$ is of
class $b$ if and only if: when $n \ge 3$, $a$ requires strong completeness whenever $b$ does; when
$n \ge 2$, $a$ requires strong or eventual strong accuracy whenever $b$ requires one of them; and
$a$ requires accuracy at all times whenever $b$ does.

## Sources

- derived here from the definitions of T. D. Chandra and S. Toueg, *Unreliable failure detectors for reliable distributed systems*, Technical Report TR95-1535, Department of Computer Science, Cornell University, August 1995, §§2.1–2.4 and Figure 1 (not read; unverified); the paper appeared in the Journal of the ACM 43(2):225–267, 1996. The characterization concerns sets of detectors, not the reductions between detectors by which Chandra and Toueg compare the classes (not read; unverified).
