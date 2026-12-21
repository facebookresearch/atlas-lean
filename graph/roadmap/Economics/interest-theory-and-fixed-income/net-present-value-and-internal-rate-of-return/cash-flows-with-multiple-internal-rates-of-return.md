# Cash flows with several internal rates of return

Consider two projects with cash flows $(-1, 5, -6)$ and $(-1, 4, -4)$ at dates $0, 1, 2$ and zero thereafter. Both change sign twice. An internal rate of return is a real rate $i > -1$ at which the net present value through date $2$ is zero.

- For $(-1, 5, -6)$ the net present value is $-1 + 5/(1+i) - 6/(1+i)^2$ for every real $i$, with division by zero defined to give zero. The internal rates of return are exactly $1$ and $2$.
- For $(-1, 4, -4)$ the net present value is $-(i-1)^2/(1+i)^2$ for $i > -1$. The only internal rate of return is $1$, so a single sign change is not necessary for uniqueness.

## Background

- [A conventional project has a unique IRR](exists-unique-is-irr.md): an initial outflow followed by nonnegative inflows, at least one positive, is sufficient for uniqueness.

## Sources

- Both examples are derived here from the definitions of [net present value](npv.md) and [internal rate of return](is-irr.md).
