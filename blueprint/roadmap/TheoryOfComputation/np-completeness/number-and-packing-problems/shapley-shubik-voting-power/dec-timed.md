# Timed decrement

Each visited bit is one counted event: a low `false` becomes `true`
(a borrow), and the first `true` becomes `false`, or is deleted when it is the last bit.
