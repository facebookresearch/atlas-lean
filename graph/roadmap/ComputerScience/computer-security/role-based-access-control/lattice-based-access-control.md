# Lattice-based access control

Let $U$ be a set of users, $S$ a set of subjects, $O$ a set of objects and $\alpha$ a set of values, and let $SC$ be a finite lattice of security labels, ordered by dominance $\le$, with joins as least upper bounds. Let $\mathrm{label}$ assign a label to each subject and to each object, let $\mathrm{clearance}$ assign a label to each user, let $\mathrm{canRun}$ be a relation between users and subjects, and let $\mathrm{canRead}$ and $\mathrm{canWrite}$ be relations between subjects and objects. Labels do not change (tranquillity). Let $\mathrm{strict}$ be a Boolean that selects the write rule. Assume:

- a user $u$ can run a subject $s$ if and only if $\mathrm{label}(s) \le \mathrm{clearance}(u)$;
- *simple security property:* $s$ can read $o$ only if $\mathrm{label}(o) \le \mathrm{label}(s)$;
- *liberal $*$-property* (when $\mathrm{strict}$ is false): $s$ can write $o$ only if $\mathrm{label}(s) \le \mathrm{label}(o)$;
- *strict $*$-property* (when $\mathrm{strict}$ is true): $s$ can write $o$ only if $\mathrm{label}(s) = \mathrm{label}(o)$.

A store assigns a value in $\alpha$ to each subject and to each object. For a label $\ell$, two stores $\sigma_1$ and $\sigma_2$ are [low equivalent at $\ell$](../information-flow/security-levels-policies-and-low-equivalence.md) when $\sigma_1(x) = \sigma_2(x)$ for every subject or object $x$ with $\mathrm{label}(x) \le \ell$.

Then for every subject $s$, object $o$, label $\ell$ and stores $\sigma_1$ and $\sigma_2$ that are low equivalent at $\ell$:

- if $s$ can read $o$, the stores obtained from $\sigma_1$ and from $\sigma_2$ by giving $s$ the value of $o$ in that store are low equivalent at $\ell$; and
- if $s$ can write $o$, the stores obtained from $\sigma_1$ and from $\sigma_2$ by giving $o$ the value of $s$ in that store are low equivalent at $\ell$.

## Sources

- S. Osborn, R. Sandhu and Q. Munawer, "Configuring role-based access control to enforce mandatory and discretionary access control policies", *ACM Transactions on Information and System Security* 3(2):85–106, 2000, <https://www.profsandhu.com/journals/tissec/dac00(org).pdf>: Section 3, Definitions 2–5.
