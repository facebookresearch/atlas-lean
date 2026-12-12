# Comparing mechanisms by vulnerability to manipulation

Ranking mechanisms by the set of preference profiles at which some student can profitably misreport, constrained deferred acceptance becomes less manipulable as allowed list length grows, and the constrained Boston mechanism is more manipulable than constrained deferred acceptance.

**Setting.** School choice problems have strict priorities and capacities. For $k\geq1$, $\mathrm{GS}_k$ is student-proposing deferred acceptance applied after truncating every reported ranking to its top $k$ schools, and $\mathrm{Boston}_k$ is the [Boston (immediate acceptance) mechanism](boston-immediate-acceptance.md) applied to rankings truncated to length $k$. A profile is vulnerable under a mechanism if some student can obtain a strictly preferred assignment by reporting a different admissible ranking. Mechanism $\psi$ is at least as manipulable as $\varphi$ if every profile vulnerable under $\varphi$ is vulnerable under $\psi$; it is more manipulable if in addition some profile is vulnerable under $\psi$ but not under $\varphi$.

**Theorem (Pathak and Sonmez 2013).**

- If $\ell>k>0$ and there are at least $\ell$ schools, then $\mathrm{GS}_k$ is more manipulable than $\mathrm{GS}_\ell$.
- If $k>1$ and there are at least $k$ schools, then $\mathrm{Boston}_k$ is more manipulable than $\mathrm{GS}_k$, and more manipulable than $\mathrm{GS}_\ell$ for every $\ell>k$ when there are at least $\ell$ schools.

## Expansion

- For constrained deferred acceptance, show that a profitable deviation under $\mathrm{GS}_\ell$ at a profile can be shortened into a profitable deviation under $\mathrm{GS}_k$ at the same profile.
- Construct a profile at which some student must leave a needed school off a $k$-list but not off an $\ell$-list, giving strictness.
- For Boston, show that any profile vulnerable under $\mathrm{GS}_k$ is vulnerable under $\mathrm{Boston}_k$, using that Boston rewards ranking a school first, and exhibit a profile vulnerable only under Boston.

## Depends on

- [Boston (immediate acceptance) mechanism](boston-immediate-acceptance.md)

## Proof depends on

- [Boston (immediate acceptance) mechanism](boston-immediate-acceptance.md)

## Sources

- P. A. Pathak and T. Sonmez, School Admissions Reform in Chicago and England: Comparing Mechanisms by Their Vulnerability to Manipulation, American Economic Review 103(1) (2013) 80-106: [doi:10.1257/aer.103.1.80](https://doi.org/10.1257/aer.103.1.80).
- Related record (working-paper version): [NBER Working Paper 16783](https://doi.org/10.3386/w16783).
