# Live slots le

The sweep uses at most `4 * n` live status and queue slots whenever the status has no
repeated indices, there are at most `2 * n` pending endpoints, and the queued crossings have
distinct keys of consecutive status pairs. The bound excludes the caller's accumulator.
