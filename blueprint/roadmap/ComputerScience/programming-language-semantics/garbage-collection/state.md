# State

To-space addresses are word offsets. Each object has one header word followed by its
pointer fields. `Sum.inl` denotes a from-space pointer; `Sum.inr` denotes a to-space pointer.
The allocation log records original cells in allocation order.
