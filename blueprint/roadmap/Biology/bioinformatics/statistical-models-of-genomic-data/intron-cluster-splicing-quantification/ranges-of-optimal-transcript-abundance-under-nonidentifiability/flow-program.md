# Flow Program

An oracle program. A `step` charges one constant-size record read, marking-bit test,
record/list-cell write, or scalar subtraction in a unit-cost real RAM model. Oracle calls
are separate instructions; their running times are excluded from these local steps.
