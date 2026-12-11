# Kinetic data structures: certificates, events and performance criteria

A kinetic data structure (KDS) keeps a combinatorial attribute of continuously moving objects up to date by maintaining a proof that its current value is correct, and repairing the proof only at the instants when one of its elementary conditions fails.

Each object follows a posted *flight plan*, a trajectory of fixed description complexity; between flight-plan updates the motion is known. The *configuration function* is the combinatorial description of the attribute of interest, for example which point is topmost, or which pair of points is closest. A KDS for it consists of:

- a set of *certificates*: elementary conditions on the moving data which together imply the current value of the configuration function (the structures in this framework use certificates that each involve a constant number of objects);
- an *event queue*, a priority queue holding each certificate keyed by its earliest failure time under the current flight plans;
- repair rules applied when the certificate at the front of the queue fails.

A certificate failure is an *event*. It is *external* when the configuration function changes there, and *internal* when the value stays the same and only its proof must change. Every correct method of maintaining the configuration function processes all external events; internal events are the price of a particular certificate set. When the flight plan of an object changes, the failure times of all certificates involving that object are recomputed.

Motions are *pseudo-algebraic* with respect to a KDS when every certificate it uses can switch between true and false at most a bounded number of times along each arc of the motion; algebraic arcs of bounded degree are pseudo-algebraic. With $n$ moving objects, call a quantity *small* when it is $O(\log^c n)$ for a constant $c$, or $O(n^{\varepsilon})$ for every $\varepsilon > 0$. The four criteria are:

- **responsive**: the worst-case time to repair the proof (and the configuration function and event queue) after one certificate failure is small;
- **efficient**: the worst-case total number of events processed is at most a small factor times the worst-case number of external events, both taken over the allowed motions (*weak efficiency*); a KDS is *strongly efficient* when the worst-case ratio, over allowed motions, of events processed to external events on the same motion is small;
- **local**: the maximum number of certificates in which any one object ever appears is small;
- **compact**: the maximum number of certificates ever present is $n$ times a small quantity.

Locality implies compactness; responsiveness and efficiency are independent of each other.

Example: for $n$ points moving on a line, keeping the points in a sorted list certified by the $n-1$ comparisons of neighbours is responsive, local and compact, but it is not efficient for the attribute "topmost point". Under constant-velocity motion every pair of points can cross, giving up to $\binom{n}{2}$ swap events, while the topmost point changes at most $n-1$ times, since the upper envelope of $n$ lines has at most $n$ pieces.

## Depends on

None.

## Proof depends on

None.

## Sources

- [L. J. Guibas, "Kinetic data structures: a state of the art report", in P. K. Agarwal, L. E. Kavraki and M. T. Mason (eds.), *Robotics: The Algorithmic Perspective* (WAFR 1998), A K Peters, 1998, pp. 201–220](https://doi.org/10.1201/9781439863886-22): Section 2 (configuration function, certificates as a proof, external and internal events, event queue), Section 3 (flight plans and their updates) and Section 4 (pseudo-algebraic motions; small quantities; responsiveness, weak and strong efficiency, locality, compactness; locality implies compactness)
- [L. J. Guibas, "Kinetic data structures: a state of the art report", in P. K. Agarwal, L. E. Kavraki and M. T. Mason (eds.), *Robotics: The Algorithmic Perspective* (WAFR 1998), A K Peters, 1998, pp. 201–220](https://doi.org/10.1201/9781439863886-22): Section 5, the sorted list as a responsive, local and compact but inefficient structure for the kinetic maximum
- [L. J. Guibas, "Kinetic data structures: a state of the art report", in P. K. Agarwal, L. E. Kavraki and M. T. Mason (eds.), *Robotics: The Algorithmic Perspective* (WAFR 1998), A K Peters, 1998 — readable copy](http://graphics.stanford.edu/courses/cs268-16-fall/Notes/g-kds.pdf)
