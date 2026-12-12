# Mailbox Step

One step of the mailbox system. A send of `m = (p, q, a)` moves `p` along a matching
transition and appends `m` to the mailbox of `q`, whoever the sender; a receive of `m` moves `q`
along a matching transition and needs `m` at the head of the mailbox of `q`, which it removes.
