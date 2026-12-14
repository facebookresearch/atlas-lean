# Crash Hoare Logic

Crash Hoare Logic extends Hoare logic with a crash condition: a specification $\{P\}\ c\ \{Q\}\ \{C\}$ states that every execution of $c$ from a state satisfying $P$ either terminates in a state satisfying $Q$ or crashes at some point in a state satisfying $C$, over the crash disk model; the crash condition holds of the disk at the crash point, and each crash outcome follows the disk model's crash relation from that disk. A recovery specification $\{P\}\ c \gg r\ \{Q\}$, for $c$ with recovery procedure $r$, has a postcondition $Q$ that may depend on whether the run completed or recovered: every execution of $c$ from a state satisfying $P$ either terminates in a state satisfying $Q$ for a completed run, or crashes, and then every run of $r$ from the post-crash disk that terminates ends in a state satisfying $Q$ for a recovered run. Here $c$ runs until it terminates or first crashes; after a crash the machine reboots and runs $r$, and only $r$ may then crash and be restarted after reboot, any number of times, until it terminates; the specification constrains only the executions in which $r$ eventually terminates. The main command $c$ is never rerun.

## Sources

- H. Chen, D. Ziegler, T. Chajed, A. Chlipala, M. F. Kaashoek and N. Zeldovich, "Using Crash Hoare logic for certifying the FSCQ file system", *SOSP 2015*
