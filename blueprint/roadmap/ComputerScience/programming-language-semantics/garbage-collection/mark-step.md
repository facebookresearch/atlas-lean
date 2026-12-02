# One step of the mark phase

If `work` is nonempty, remove its head. Mark each
previously unmarked successor that occurs in `order`, and add the resulting list in that order
before the remaining work if `stack = true` or after it if `stack = false`. A complete,
duplicate-free `order` schedules every unmarked successor exactly once. If `work` is empty,
leave the state unchanged.
