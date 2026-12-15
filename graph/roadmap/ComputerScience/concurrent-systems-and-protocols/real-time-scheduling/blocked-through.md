# Blocking through a semaphore

Job `i` can be blocked by job `j` **through** the semaphore `r`: some section of `j` that can
block `i` is guarded by `r`.

## Sources

- [L. Sha, R. Rajkumar and J. P. Lehoczky, *Priority Inheritance Protocols: An Approach to Real-Time Synchronization* (§II, p. 1177)](<https://doi.org/10.1109/12.57058>).
