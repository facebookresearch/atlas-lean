# Is Single Target Redundancy

A single-target redundancy `Red d α t` (`d = false`: past sources, future target;
`d = true`: future sources, past target) satisfies two conditions. Self-redundancy: for
nonempty `a` and `b`, `Red false {a} b` and `Red true {b} a` both equal the real mutual
information, in bits, between the past subvector on `a` and the future subvector on `b`.
Subset equality: for either `d`, a nonempty family `α` of nonempty sets, a nonempty target
`t`, `a ∈ α` and `a ⊆ b`, adding `b` to `α` leaves `Red d α t` unchanged. The joint law is
on arbitrary measurable state spaces; finite total mutual information is assumed in the
fifteen-for-free statement.
