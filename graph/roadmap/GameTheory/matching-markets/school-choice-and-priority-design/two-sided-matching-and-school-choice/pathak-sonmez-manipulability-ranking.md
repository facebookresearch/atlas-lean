# Comparing mechanisms by vulnerability to manipulation

Ranking mechanisms by the set of preference profiles at which some student can profitably misreport, constrained deferred acceptance becomes less manipulable as allowed list length grows, and the constrained Boston mechanism is more manipulable than constrained deferred acceptance.

**Setting.** School choice problems have strict priorities and capacities, and the students, capacities and priorities may vary. For $k\geq1$, $\mathrm{GS}_k$ is student-proposing deferred acceptance applied after truncating every reported ranking to its top $k$ schools, and $\mathrm{Boston}_k$ is the [Boston (immediate acceptance) mechanism](boston-immediate-acceptance.md) applied to rankings truncated to length $k$. A profile is vulnerable under a mechanism if some student can obtain a strictly preferred assignment by reporting a different admissible ranking. Mechanism $\psi$ is at least as manipulable as $\varphi$ if every profile vulnerable under $\varphi$ is vulnerable under $\psi$; it is more manipulable if in addition some profile of some problem is vulnerable under $\psi$ but not under $\varphi$. Strictness thus concerns the class of problems; in a fixed problem, for example with one student, both mechanisms can have the same vulnerable profiles.

**Theorem (Pathak and Sonmez 2013).**

- If $\ell>k>0$ and there are at least $\ell$ schools, then $\mathrm{GS}_k$ is at least as manipulable as $\mathrm{GS}_\ell$ in every problem, and some problem has a profile vulnerable under $\mathrm{GS}_k$ only, so $\mathrm{GS}_k$ is more manipulable.
- If $k>1$ and there are at least $k$ schools, then in the same sense $\mathrm{Boston}_k$ is more manipulable than $\mathrm{GS}_k$, and more manipulable than $\mathrm{GS}_\ell$ for every $\ell>k$ when there are at least $\ell$ schools: vulnerability is inherited in every problem, and some problem has a profile vulnerable under $\mathrm{Boston}_k$ only.

## Expansion

- For constrained deferred acceptance, show that if a profile is vulnerable under $\mathrm{GS}_\ell$, then some student, possibly a different one, can profit under $\mathrm{GS}_k$ at the same profile. For every list length only unmatched students can profit, and a school that a student gets by some report she also gets by listing it alone. Let student $i$ profit under $\mathrm{GS}_\ell$ by listing school $s$ alone. If $i$ is unmatched under $\mathrm{GS}_k$ too, the same report gives her $s$ there, since the other lists are shorter. Otherwise $i$ is matched under $\mathrm{GS}_k$ but not under $\mathrm{GS}_\ell$. Longer lists never lower the number of matched students, so some student $j$ is unmatched under $\mathrm{GS}_k$ and gets a school $s'$ under $\mathrm{GS}_\ell$. For the same reasons this $j$ profits under $\mathrm{GS}_k$ by listing $s'$ alone.
- Construct a profile at which some student must leave a needed school off a $k$-list but not off an $\ell$-list, giving strictness.
- For Boston, show that any profile vulnerable under $\mathrm{GS}_k$ is vulnerable under $\mathrm{Boston}_k$, using that Boston rewards ranking a school first, and exhibit a profile vulnerable only under Boston.

## Depends on

- [Boston (immediate acceptance) mechanism](boston-immediate-acceptance.md)

## Proof depends on

- [Boston (immediate acceptance) mechanism](boston-immediate-acceptance.md)

## Sources

- P. A. Pathak and T. Sonmez, School Admissions Reform in Chicago and England: Comparing Mechanisms by Their Vulnerability to Manipulation, American Economic Review 103(1) (2013) 80-106: [doi:10.1257/aer.103.1.80](https://doi.org/10.1257/aer.103.1.80).
- Related record (working-paper version): [NBER Working Paper 16783](https://doi.org/10.3386/w16783).
