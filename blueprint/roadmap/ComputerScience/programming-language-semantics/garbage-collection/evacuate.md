# Evacuate

Reuse a forwarding pointer, or append an object and install its forwarding pointer.
Charge one lookup; a new object additionally costs four bookkeeping operations and one copy
per pointer field. Maps, pointer arithmetic and allocation-log appends have unit cost.
