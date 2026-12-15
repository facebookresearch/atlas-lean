# One blocking episode

In an admissible execution, the released and unfinished job `i` is blocked by the
`k`-th critical section of job `j` over the slots `[t, e)`: job `j` has strictly lower priority,
holds the section throughout those slots and has left it at `e`, job `i` executes no instruction
in any of them, and at `e` job `i` can continue. This is the paper's "`J` has to wait for `Jⱼ`
to exit the section in order to continue", read on the one-processor semantics.

The last condition is what ties the wait to *this* section. Without it an inner section of a
nest would qualify whenever the victim happens to be waiting on the enclosing one: the victim
would sit still across the inner section's whole lifetime while in fact waiting for the outer
lock, which its exit does not release. Requiring the victim to be able to continue once the
section is left keeps exactly the sections whose exit is what it waits for.

Waiting for a job of higher or equal priority is excluded by `w.base i < w.base j`, since a
smaller rank means a more urgent job.

## Sources

- [L. Sha, R. Rajkumar and J. P. Lehoczky, *Priority Inheritance Protocols: An Approach to Real-Time Synchronization* (§II, p. 1176)](<https://doi.org/10.1109/12.57058>).
