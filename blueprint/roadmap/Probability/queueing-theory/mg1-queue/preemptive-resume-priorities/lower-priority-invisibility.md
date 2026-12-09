# Why lower-priority customers are invisible

Consider a single-server M/G/1 queue with independent Poisson arrival streams indexed by $1,\ldots,r$. Service requirements are independent of the arrivals and of each other, with a common distribution within each class. The server works at unit rate on the highest-priority class present (class $1$ is highest), in arrival order within each class. A preempted service resumes where it stopped, with no work lost and no switching time.

Fix a class $i$. Delete all arrivals of classes $i+1,\ldots,r$, keeping the arrivals and service requirements of classes $1,\ldots,i$ unchanged. Starting with the same ordered customers and remaining requirements in those retained classes, a class-$i$ customer starts service and departs at the same times in both queues. In particular its wait for first service and its sojourn time are unchanged.

Whenever a retained customer is present, both servers work on the same retained customer: a lower-priority job can use only time the retained classes would leave idle. In particular, finding such a job in service causes no delay at arrival.

## Depends on

- [Poisson process](../../../point-processes/poisson-processes/is-poisson-process.md)

## Sources

- I. Adan and J. Resing, [*Queueing Systems*](https://iadan.win.tue.nl/queueing.pdf), March 26, 2015, chapter 9, p. 89 (priority rules), and §9.2, p. 92 (removal of the lower-priority streams).
