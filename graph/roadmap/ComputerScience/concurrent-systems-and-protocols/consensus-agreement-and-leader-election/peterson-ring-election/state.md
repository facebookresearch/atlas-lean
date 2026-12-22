# States of Peterson's ring election

The ring has processes $0, \dots, n$, and each sends
to its successor, as in the Chang–Roberts model. A state records, for each process, the FIFO
channel of the values sent to it and not yet received, oldest first, its mode, and the number of
the last phase it has started; it also records the number of messages sent so far.

## Sources

- introduced here, for the basic algorithm of G. L. Peterson, "An O(n log n) unidirectional algorithm for the circular extrema problem", ACM Transactions on Programming Languages and Systems 4(4) (1982), 758–762, Section 2, which gives it there as the code run by each process of an asynchronous ring; the phase numbers and the messages sent are what its analysis in Section 3 counts.
