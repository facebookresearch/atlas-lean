# Modes of a process in Peterson's ring election

A process in mode `waitFirst tid` waits
for the first value of a phase and stores its temporary value `tid`. A process in mode
`waitSecond tid ntid` waits for the second value and stores both `tid` and the first value
received, `ntid`. The other two modes are `relay` and `elected`.

## Sources

- introduced here, for the basic algorithm of G. L. Peterson, "An O(n log n) unidirectional algorithm for the circular extrema problem", ACM Transactions on Programming Languages and Systems 4(4) (1982), 758–762, Section 2, which gives it there as the code run by each process of an asynchronous ring. There a process that receives its own initial value considers itself elected, and how the election ends is left to the standard assumptions of Chang and Roberts; that an elected process stops is introduced here.
